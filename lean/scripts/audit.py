#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00
"""Check all mapped claims across SurfaceCycles and Periodic and compare with AUDIT.md."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|unsafe|extern|implemented_by|csimp|"
    r"native_decide|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b"
    r"|\bdecide\s+\+native"
)
LINE = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
    re.M,
)


def validate(ok, message):
    if not ok:
        raise ValueError(message)


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(newline="", encoding="utf-8") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    names = [row["lean_declaration"] for row in rows]
    validate(len(set(names)) == len(names) > 0, "Invalid claim count")
    for name in names:
        validate(re.fullmatch(r"(?:SurfaceCycles|Periodic)\.[A-Za-z_][A-Za-z_0-9]*", name), name)
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    compared = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    validate(compared == config["theorem_names"], "Claim list differs from comparator.json")
    validate(set(config["permitted_axioms"]) == ALLOWED, "Different axiom policy")
    return names, compared


def extract_challenge_sorry_targets(code):
    ns_stack = []
    targets = []
    lines = code.splitlines()
    for idx, line in enumerate(lines):
        m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^theorem\s+([A-Za-z_][A-Za-z_0-9_]*)\b", line)
        if m_thm:
            # Check if this theorem ends with `  sorry` before the next top-level decl
            for j in range(idx + 1, min(len(lines), idx + 45)):
                if re.match(r"^(?:theorem|lemma|def|structure|inductive|abbrev|end)\b", lines[j]):
                    break
                if lines[j] == "  sorry":
                    prefix = ".".join(ns_stack)
                    targets.append(f"{prefix}.{m_thm.group(1)}" if prefix else m_thm.group(1))
                    break
    return targets


def strip_comments(code):
    out = []
    i, n, depth = 0, len(code), 0
    while i < n:
        if depth == 0 and code[i:i + 2] == "--":
            while i < n and code[i] != "\n":
                i += 1
        elif code[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and code[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(code[i])
            i += 1
        else:
            if code[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def scan(compared):
    for path in sorted(ROOT.rglob("*.lean")):
        relative = path.relative_to(ROOT)
        if ".lake" in relative.parts or ".git" in relative.parts:
            continue
        code = path.read_text(encoding="utf-8")
        if relative.as_posix() == "RegistryChallenge.lean":
            targets = extract_challenge_sorry_targets(code)
            validate(targets == compared, f"Challenge targets mismatch: {targets} vs {compared}")
            code, count = re.subn(r"^  sorry$", "", code, flags=re.M)
            validate(count == len(compared), f"Challenge proof slots: {count} vs {len(compared)}")
        stripped = strip_comments(code)
        match = BAD.search(stripped)
        validate(match is None, f"Disallowed declaration or token in {relative}: {match}")


def parse(names, output):
    table = {}
    for name, deps in LINE.findall(output):
        validate(name not in table, f"Duplicate report {name}")
        table[name] = {value.strip() for value in deps.split(",") if value.strip()}
        validate(table[name] <= ALLOWED, f"Extra axioms for {name}: {table[name] - ALLOWED}")
    validate(set(names) == set(table), f"Missing or unexpected reports: {set(names) ^ set(table)}")
    return table


def report(names):
    source = (
        "import SurfaceCycles\nimport Periodic\n"
        + "".join(f"#print axioms {name}\n" for name in names)
    )
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input=source,
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    )
    table = parse(names, result.stdout)
    lines = [
        "# Axiom dependencies",
        "",
        "The mathematical hypotheses are in the statement types.",
        "See [the claim map](CLAIM_MAP.tsv) for scope.",
        "",
        "| Declaration | Lean axioms |",
        "| --- | --- |",
    ]
    for name in names:
        labels = ", ".join(sorted(table[name])) or "None"
        lines.append(f"| {name} | {labels} |")
    return "\n".join(lines) + "\n"


def test():
    good = "'A' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
    validate(parse(["A"], good)["A"] == ALLOWED, "Multiline report")
    for text in ["", good + "\n" + good, good.replace("propext", "sorryAx")]:
        try:
            parse(["A"], text)
        except ValueError:
            continue
        raise AssertionError("Accepted a bad report")
    print("PASS Report controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for flag in ["test", "scan", "markdown"]:
        modes.add_argument("--" + flag, action="store_true")
    args = parser.parse_args()
    if args.test:
        return test()
    names, compared = claims()
    scan(compared)
    if args.scan:
        return print("PASS Source and claim list.")
    content = report(names)
    if args.markdown:
        return print(content, end="")
    validate((ROOT / "AUDIT.md").read_text(encoding="utf-8") == content, "Audit report changed")
    print(f"PASS Axiom audit of {len(names)} declarations.")


if __name__ == "__main__":
    main()
