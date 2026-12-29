-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Profile
@[expose] public section
noncomputable section

open Real

namespace Periodic.Fourier

variable {d e : ℕ} {f g : ℝ → ℝ}

private def harmonic (j : ℕ) (a b t : ℝ) : ℝ :=
  a * cos ((j : ℝ) * t) + b * sin ((j : ℝ) * t)

/-- Allow repeated frequencies until the last step, when we collect coefficients. -/
private inductive HarmonicSum (d : ℕ) : (ℝ → ℝ) → Prop
  | term {j : ℕ} (hj : j ≤ d) (a b : ℝ) : HarmonicSum d (fun t => harmonic j a b t)
  | add {f g : ℝ → ℝ} : HarmonicSum d f → HarmonicSum d g →
      HarmonicSum d (fun t => f t + g t)

private theorem HarmonicSum.mono (hf : HarmonicSum d f) (hde : d ≤ e) :
    HarmonicSum e f := by
  induction hf with
  | term hj a b => exact .term (hj.trans hde) a b
  | add _ _ ihf ihg => exact .add ihf ihg

/-- Order the two frequencies so that the difference is a natural number.
The product-to-sum identities then give just two frequencies, both at most i + j. -/
private theorem harmonic_mul_of_le {i j : ℕ} (hji : j ≤ i) (hij : i + j ≤ d)
    (a b c s : ℝ) :
    HarmonicSum d (fun t => harmonic i a b t * harmonic j c s t) := by
  have h : (fun t => harmonic i a b t * harmonic j c s t) =
      (fun t => harmonic (i + j) ((a * c - b * s) / 2) ((b * c + a * s) / 2) t +
        harmonic (i - j) ((a * c + b * s) / 2) ((b * c - a * s) / 2) t) := by
    funext t
    unfold harmonic
    rw [Nat.cast_add, Nat.cast_sub hji, add_mul (i : ℝ), sub_mul (i : ℝ),
      cos_add, sin_add, cos_sub, sin_sub]
    ring
  rw [h]
  exact .add (.term hij _ _) (.term (by omega) _ _)

private theorem HarmonicSum.mul (hf : HarmonicSum d f) (hg : HarmonicSum e g) :
    HarmonicSum (d + e) (fun t => f t * g t) := by
  induction hf with
  | add _ _ ihf ihg =>
    simp only [add_mul]
    exact .add ihf ihg
  | @term i hi a b =>
    induction hg with
    | add _ _ ihf ihg =>
      simp only [mul_add]
      exact .add ihf ihg
    | @term j hj c s =>
      rcases le_total j i with h | h
      · exact harmonic_mul_of_le h (Nat.add_le_add hi hj) a b c s
      · simp only [mul_comm (harmonic i a b _)]
        exact harmonic_mul_of_le h (by omega) c s a b

/-- Restriction to the unit circle turns total degree into a frequency bound. -/
private theorem harmonicSum_of_deg {p : Scalar} (hp : Deg 1 d p) :
    HarmonicSum d (fun t => p (cos t) (sin t)) := by
  induction hp with
  | const c => simpa [harmonic] using HarmonicSum.term (le_refl 0) c 0
  | fst => simpa [harmonic] using HarmonicSum.term (le_refl 1) 1 0
  | snd => simpa [harmonic] using HarmonicSum.term (le_refl 1) 0 1
  | add _ _ ihp ihq => exact ihp.add ihq
  | mul _ _ ihp ihq => exact ihp.mul ihq
  | mono _ hde ih => exact ih.mono hde

private theorem HarmonicSum.coefficients (hf : HarmonicSum d f) :
    ∃ a b : Fin (d + 1) → ℝ, ∀ t, f t = ∑ j : Fin (d + 1),
      (a j * cos ((j.val : ℝ) * t) + b j * sin ((j.val : ℝ) * t)) := by
  induction hf with
  | @term j hj a b =>
    let k : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine ⟨fun l => if l = k then a else 0, fun l => if l = k then b else 0, ?_⟩
    intro t
    rw [Finset.sum_eq_single k]
    · simp [harmonic, k]
    · intro l _ h
      simp [h]
    · simp
  | add _ _ ihf ihg =>
    obtain ⟨a, b, hf⟩ := ihf
    obtain ⟨c, s, hg⟩ := ihg
    refine ⟨fun j => a j + c j, fun j => b j + s j, fun t => ?_⟩
    simp only [hf, hg, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

open Periodic.Profile

/-- Increasing the frequency by one uses the angle addition formulas and
raises the polynomial degree bound by one. -/
theorem trig_harmonics (j : ℕ) :
    Trig j (fun t => cos ((j : ℝ) * t)) ∧ Trig j (fun t => sin ((j : ℝ) * t)) := by
  induction j with
  | zero => simpa using And.intro (trig_const 0 1) (trig_const 0 0)
  | succ j ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, cos_add, sin_add]
    exact ⟨trig_sub (trig_mul ih.1 trig_cos) (trig_mul ih.2 trig_sin),
      trig_add (trig_mul ih.2 trig_cos) (trig_mul ih.1 trig_sin)⟩

/-- Every choice of real coefficients gives a trigonometric polynomial of degree at most d. -/
theorem trig_fourier_sum (a b : Fin (d + 1) → ℝ) :
    Trig d (fun t => ∑ j : Fin (d + 1),
      (a j * cos ((j.val : ℝ) * t) + b j * sin ((j.val : ℝ) * t))) := by
  refine trig_sum Finset.univ (fun (j : Fin (d + 1)) t =>
    a j * cos ((j.val : ℝ) * t) + b j * sin ((j.val : ℝ) * t)) ?_
  intro j _
  obtain ⟨hc, hs⟩ := trig_harmonics j.val
  exact trig_mono (trig_add (trig_const_mul (a j) hc) (trig_const_mul (b j) hs))
    (Nat.le_of_lt_succ j.isLt)

/-- The polynomial and real Fourier descriptions agree with the same degree bound.
The constant term is the cosine coefficient at frequency zero. -/
theorem trig_iff_fourier :
    Trig d f ↔ ∃ a b : Fin (d + 1) → ℝ, ∀ t, f t = ∑ j : Fin (d + 1),
      (a j * cos ((j.val : ℝ) * t) + b j * sin ((j.val : ℝ) * t)) := by
  constructor
  · rintro ⟨p, hp, he⟩
    rw [funext he]
    exact (harmonicSum_of_deg hp).coefficients
  · rintro ⟨a, b, he⟩
    rw [funext he]
    exact trig_fourier_sum a b

end Periodic.Fourier
