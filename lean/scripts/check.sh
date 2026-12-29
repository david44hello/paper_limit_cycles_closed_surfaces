#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} = --test ]]; then exec python3 -B scripts/audit.py --test; fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if ! test -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean; then
  lake exe cache get
fi
lake --no-cache build SurfaceCycles Periodic RegistrySolution
python3 -B scripts/audit.py
echo "PASS Build, source scan and declaration audit."
