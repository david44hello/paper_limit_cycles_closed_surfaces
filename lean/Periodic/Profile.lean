-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section

open Real

namespace Periodic.Profile

section TrigonometricPolynomials

variable {d e : ℕ} {f g : ℝ → ℝ}

theorem trig_mono (hf : Trig d f) (hde : d ≤ e) : Trig e f := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, hp.mono hde, he⟩

theorem trig_const (d : ℕ) (c : ℝ) : Trig d (fun _ => c) :=
  ⟨_, (Deg.const c).mono (Nat.zero_le d), fun _ => rfl⟩

theorem trig_cos : Trig 1 cos := ⟨_, Deg.fst, fun _ => rfl⟩

theorem trig_sin : Trig 1 sin := ⟨_, Deg.snd, fun _ => rfl⟩

theorem trig_add (hf : Trig d f) (hg : Trig d g) : Trig d (fun t => f t + g t) := by
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨q, hq, hgq⟩ := hg
  exact ⟨_, hp.add hq, fun t => congrArg₂ (· + ·) (hfp t) (hgq t)⟩

theorem trig_mul (hf : Trig d f) (hg : Trig e g) : Trig (d + e) (fun t => f t * g t) := by
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨q, hq, hgq⟩ := hg
  exact ⟨_, hp.mul hq, fun t => congrArg₂ (· * ·) (hfp t) (hgq t)⟩

theorem trig_const_mul (c : ℝ) (hf : Trig d f) : Trig d (fun t => c * f t) := by
  simpa only [zero_add] using trig_mul (trig_const 0 c) hf

theorem trig_mul_const (hf : Trig d f) (c : ℝ) : Trig d (fun t => f t * c) :=
  trig_mul hf (trig_const 0 c)

theorem trig_div_const (hf : Trig d f) (c : ℝ) : Trig d (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact trig_mul_const hf _

theorem trig_neg (hf : Trig d f) : Trig d (fun t => -f t) := by
  simpa only [neg_one_mul] using trig_const_mul (-1) hf

theorem trig_sub (hf : Trig d f) (hg : Trig d g) : Trig d (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using trig_add hf (trig_neg hg)

theorem trig_pow (hf : Trig d f) (n : ℕ) : Trig (n * d) (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using trig_const 0 1
  | succ n ih =>
    simp only [Nat.succ_mul, pow_succ]
    exact trig_mul ih hf

variable {ι : Type*}

theorem trig_sum (s : Finset ι) (u : ι → ℝ → ℝ) (hu : ∀ i ∈ s, Trig d (u i)) :
    Trig d (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using trig_const d 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact trig_add (hu i (Finset.mem_insert_self ..))
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem trig_prod (s : Finset ι) (u : ι → ℝ → ℝ) (hu : ∀ i ∈ s, Trig d (u i)) :
    Trig (s.card * d) (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using trig_const 0 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rw [Nat.add_comm]
    exact trig_mul (hu i (Finset.mem_insert_self ..))
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- Substitution into a polynomial multiplies the two degree bounds. -/
theorem trig_eval {p : Polynomial ℝ} (hp : p.natDegree ≤ e) (hf : Trig d f) :
    Trig (e * d) (fun t => p.eval (f t)) := by
  simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine trig_sum _ (fun i t => p.coeff i * f t ^ i) ?_
  intro i hi
  exact trig_mono (trig_const_mul _ (trig_pow hf i))
    (Nat.mul_le_mul_right d (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem trig_sin_sub (a : ℝ) : Trig 1 (fun t => sin (t - a)) := by
  simp only [sin_sub]
  exact trig_sub (trig_mul_const trig_sin _) (trig_mul_const trig_cos _)

theorem trig_cos_sub (a : ℝ) : Trig 1 (fun t => cos (t - a)) := by
  simp only [cos_sub]
  exact trig_add (trig_mul_const trig_cos _) (trig_mul_const trig_sin _)

end TrigonometricPolynomials

section Calculus

variable {d : ℕ} {f : ℝ → ℝ}

/-- The circle derivative sends the coordinate functions to minus sine and cosine.
The product rule therefore preserves the degree bound at every step. -/
private theorem circle_derivative {p : Scalar} (hp : Deg 1 d p) :
    ∃ q : Scalar, Deg 1 d q ∧
      ∀ t, HasDerivAt (fun u => p (cos u) (sin u)) (q (cos t) (sin t)) t := by
  induction hp with
  | const c => exact ⟨_, Deg.const 0, fun t => hasDerivAt_const t c⟩
  | fst =>
    refine ⟨fun _ y => -y, ?_, Real.hasDerivAt_cos⟩
    simpa only [neg_one_mul] using (Deg.const (-1) : Deg 1 0 _).mul Deg.snd
  | snd => exact ⟨_, Deg.fst, Real.hasDerivAt_sin⟩
  | add _ _ ihp ihr =>
    obtain ⟨q, hq, hq'⟩ := ihp
    obtain ⟨s, hs, hs'⟩ := ihr
    exact ⟨_, hq.add hs, fun t => (hq' t).add (hs' t)⟩
  | mul hp hr ihp ihr =>
    obtain ⟨q, hq, hq'⟩ := ihp
    obtain ⟨s, hs, hs'⟩ := ihr
    exact ⟨_, (hq.mul hr).add (hp.mul hs), fun t => (hq' t).mul (hs' t)⟩
  | mono _ hde ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    exact ⟨q, hq.mono hde, hq'⟩

theorem trig_deriv (hf : Trig d f) : Trig d (deriv f) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hq'⟩ := circle_derivative hp
  rw [show f = fun t => p (cos t) (sin t) from funext he]
  exact ⟨q, hq, fun t => (hq' t).deriv⟩

theorem trig_contDiff (hf : Trig d f) : ContDiff ℝ ⊤ f := by
  obtain ⟨p, hp, he⟩ := hf
  rw [show f = fun t => p (cos t) (sin t) from funext he]
  clear he
  induction hp with
  | const => exact contDiff_const
  | fst => exact Real.contDiff_cos
  | snd => exact Real.contDiff_sin
  | add _ _ ihp ihq => exact ihp.add ihq
  | mul _ _ ihp ihq => exact ihp.mul ihq
  | mono _ _ ih => exact ih

theorem trig_differentiable (hf : Trig d f) : Differentiable ℝ f :=
  (trig_contDiff hf).differentiable (by simp)

theorem trig_periodic (hf : Trig d f) : Function.Periodic f (2 * π) := by
  obtain ⟨p, _, he⟩ := hf
  intro t
  rw [he, he t, cos_add_two_pi, sin_add_two_pi]

theorem integral_deriv_eq_zero (hf : Trig d f) (b : ℝ) :
    (∫ t in b..b + 2 * π, deriv f t) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => trig_differentiable hf t)
    ((trig_contDiff (trig_deriv hf)).continuous.intervalIntegrable _ _),
    trig_periodic hf b, sub_self]

end Calculus

section Profiles

variable {L : ℕ}

/-- The factor with a double zero at node j, repeated every turn. -/
def D (τ : Fin L → ℝ) (j : Fin L) (t : ℝ) : ℝ :=
  1 - cos (t - τ j)

/-- The normalized product omits the node whose polynomial it multiplies. -/
def weight (m : ℕ) (τ : Fin L → ℝ) (i : Fin L) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (D τ j t / D τ j (τ i)) ^ (m / 2 + 1)

def summand (m : ℕ) (τ ε w : Fin L → ℝ) (Q : Fin L → Polynomial ℝ)
    (N : ℝ) (i : Fin L) (t : ℝ) : ℝ :=
  (Q i).eval (ε i * N * sin (t - τ i) / w i) * weight m τ i t

/-- Circle profile with signed directions ε, widths w, and scale N.
The squared product suppresses the antipodal zeros of the sine arguments. -/
def H (m : ℕ) (τ ε w : Fin L → ℝ) (Q : Fin L → Polynomial ℝ) (N t : ℝ) : ℝ :=
  1 / N ^ 2 + N ^ 2 * (∏ j, D τ j t ^ 2) + ∑ i, summand m τ ε w Q N i t

variable {m : ℕ} {τ : Fin L → ℝ} {Q : Fin L → Polynomial ℝ} {N : ℝ}

theorem trig_D (τ : Fin L → ℝ) (j : Fin L) : Trig 1 (D τ j) :=
  trig_sub (trig_const 1 1) (trig_cos_sub (τ j))

theorem trig_weight (m : ℕ) (τ : Fin L → ℝ) (i : Fin L) :
    Trig ((L - 1) * (m / 2 + 1)) (weight m τ i) := by
  have hp := trig_prod (Finset.univ.erase i)
    (fun j t => (D τ j t / D τ j (τ i)) ^ (m / 2 + 1))
    (fun j _ => trig_pow (trig_div_const (trig_D τ j) _) _)
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, mul_one] at hp
  exact hp

theorem trig_summand (τ ε w : Fin L → ℝ) (N : ℝ) (i : Fin L)
    (hQ : (Q i).natDegree ≤ m) :
    Trig (m + (L - 1) * (m / 2 + 1)) (summand m τ ε w Q N i) := by
  have h := trig_eval hQ
    (trig_div_const (trig_const_mul (ε i * N) (trig_sin_sub (τ i))) (w i))
  rw [mul_one] at h
  exact trig_mul h (trig_weight m τ i)

/-- Each summand uses at most m degrees at each of the L nodes.
For the empty family only the constant terms remain. -/
theorem trig_H (τ ε w : Fin L → ℝ) (N : ℝ) (hm : 2 ≤ m)
    (hQ : ∀ i, (Q i).natDegree ≤ m) : Trig (L * m) (H m τ ε w Q N) := by
  have hprod : Trig (L * 2) (fun t => ∏ j, D τ j t ^ 2) := by
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      trig_prod Finset.univ (fun j t => D τ j t ^ 2) (fun j _ => trig_pow (trig_D τ j) 2)
  refine trig_add (trig_add (trig_const _ _) (trig_const_mul (N ^ 2)
    (trig_mono hprod (Nat.mul_le_mul_left L hm)))) ?_
  refine trig_sum Finset.univ (summand m τ ε w Q N) ?_
  intro i _
  refine trig_mono (trig_summand τ ε w N i (hQ i)) ?_
  calc
    m + (L - 1) * (m / 2 + 1) ≤ m + (L - 1) * m :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = L * m := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel i.pos]

theorem D_nonneg (τ : Fin L → ℝ) (j : Fin L) (t : ℝ) : 0 ≤ D τ j t :=
  sub_nonneg.mpr (cos_le_one _)

@[simp] theorem D_self (τ : Fin L → ℝ) (i : Fin L) : D τ i (τ i) = 0 := by
  simp [D]

variable (hD : ∀ i j, i ≠ j → 0 < D τ j (τ i))
  (hQ : ∀ i x, 0 ≤ (Q i).eval x)

include hD in
theorem weight_nonneg (m : ℕ) (i : Fin L) (t : ℝ) : 0 ≤ weight m τ i t := by
  refine Finset.prod_nonneg fun j hj => pow_nonneg (div_nonneg (D_nonneg τ j t) ?_) _
  exact (hD i j (Finset.mem_erase.mp hj).1.symm).le

include hD in
theorem weight_self (m : ℕ) (i : Fin L) : weight m τ i (τ i) = 1 := by
  refine Finset.prod_eq_one fun j hj => ?_
  rw [div_self (hD i j (Finset.mem_erase.mp hj).1.symm).ne', one_pow]

theorem weight_other (m : ℕ) (τ : Fin L → ℝ) {i j : Fin L} (hij : i ≠ j) :
    weight m τ i (τ j) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) ?_
  simp

include hD in
/-- The profile takes the prescribed central value up to the positive offset. -/
theorem H_at_node (m : ℕ) (ε w : Fin L → ℝ) (Q : Fin L → Polynomial ℝ)
    (N : ℝ) (i : Fin L) :
    H m τ ε w Q N (τ i) = 1 / N ^ 2 + (Q i).eval 0 := by
  have hp : (∏ j, D τ j (τ i) ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  unfold H
  rw [hp, mul_zero, add_zero, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [summand, weight_self hD]
  · intro j _ hji
    simp [summand, weight_other m τ hji]

include hD hQ

theorem summand_nonneg (m : ℕ) (ε w : Fin L → ℝ) (N : ℝ) (i : Fin L) (t : ℝ) :
    0 ≤ summand m τ ε w Q N i t :=
  mul_nonneg (hQ i _) (weight_nonneg hD m i t)

theorem baseline_le_H (m : ℕ) (ε w : Fin L → ℝ) (N t : ℝ) :
    1 / N ^ 2 + N ^ 2 * (∏ j, D τ j t ^ 2) ≤ H m τ ε w Q N t :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => summand_nonneg hD hQ m ε w N i t)

theorem offset_le_H (m : ℕ) (ε w : Fin L → ℝ) (N t : ℝ) :
    1 / N ^ 2 ≤ H m τ ε w Q N t :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg N)
    (Finset.prod_nonneg fun j _ => sq_nonneg (D τ j t)))).trans
      (baseline_le_H hD hQ m ε w N t)

theorem summand_le_H (m : ℕ) (ε w : Fin L → ℝ) (N : ℝ) (i : Fin L) (t : ℝ) :
    summand m τ ε w Q N i t ≤ H m τ ε w Q N t := by
  refine le_trans (Finset.single_le_sum
    (f := fun j => summand m τ ε w Q N j t)
    (fun j _ => summand_nonneg hD hQ m ε w N j t) (Finset.mem_univ i)) ?_
  exact le_add_of_nonneg_left (add_nonneg (div_nonneg zero_le_one (sq_nonneg N))
    (mul_nonneg (sq_nonneg N) (Finset.prod_nonneg fun j _ => sq_nonneg (D τ j t))))

theorem H_pos (m : ℕ) (ε w : Fin L → ℝ) (hN : 0 < N) (t : ℝ) :
    0 < H m τ ε w Q N t :=
  lt_of_lt_of_le (by positivity) (offset_le_H hD hQ m ε w N t)

end Profiles

section Coefficients

/-- The quadratic coefficient when the cubic coefficient is prescribed. -/
def B (h : ℝ → ℝ) (N t : ℝ) : ℝ := -deriv h t / √N

/-- Reciprocal of the distinguished solution in the second family. -/
def P (h : ℝ → ℝ) (N t : ℝ) : ℝ := 2 * h t / N

/-- The cubic coefficient determined by the reciprocal p and the fixed g. -/
def A (p g : ℝ → ℝ) (t : ℝ) : ℝ := -p t * (deriv p t + g t)

def perturb (p g : ℝ → ℝ) (δ t : ℝ) : ℝ := p t + δ * g t

variable {d e : ℕ} {h p g : ℝ → ℝ} {N : ℝ}

theorem trig_B (hh : Trig d h) (N : ℝ) : Trig d (B h N) :=
  trig_div_const (trig_neg (trig_deriv hh)) _

theorem integral_B_eq_zero (hh : Trig d h) (N b : ℝ) :
    (∫ t in b..b + 2 * π, B h N t) = 0 := by
  unfold B
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
    integral_deriv_eq_zero hh, neg_zero, zero_div]

theorem trig_P (hh : Trig d h) (N : ℝ) : Trig d (P h N) :=
  trig_div_const (trig_const_mul 2 hh) _

theorem P_pos (hh : ∀ t, 0 < h t) (hN : 0 < N) (t : ℝ) : 0 < P h N t :=
  div_pos (mul_pos two_pos (hh t)) hN

theorem deriv_P (hh : Trig d h) (N t : ℝ) : deriv (P h N) t = 2 * deriv h t / N :=
  (((trig_differentiable hh t).hasDerivAt.const_mul 2).div_const N).deriv

theorem trig_A (hp : Trig d p) (hg : Trig e g) : Trig (d + max d e) (A p g) :=
  trig_mul (trig_neg hp) (trig_add (trig_mono (trig_deriv hp) (le_max_left _ _))
    (trig_mono hg (le_max_right _ _)))

theorem trig_A_bound (hh : Trig d h) (hg : Trig e g) (N : ℝ) :
    Trig (2 * d + e) (A (P h N) g) :=
  trig_mono (trig_A (trig_P hh N) hg) (by omega)

theorem trig_perturb (hp : Trig d p) (hg : Trig e g) (δ : ℝ) :
    Trig (max d e) (perturb p g δ) :=
  trig_add (trig_mono hp (le_max_left _ _)) (trig_const_mul δ (trig_mono hg (le_max_right _ _)))

theorem deriv_perturb (hp : Trig d p) (hg : Trig e g) (δ t : ℝ) :
    deriv (perturb p g δ) t = deriv p t + δ * deriv g t :=
  ((trig_differentiable hp t).hasDerivAt.add
    ((trig_differentiable hg t).hasDerivAt.const_mul δ)).deriv

/-- Recomputing the cubic coefficient after perturbing p costs at most
twice the larger of the two input degrees, uniformly in the parameter. -/
theorem trig_A_perturb (hp : Trig d p) (hg : Trig e g) (δ : ℝ) :
    Trig (2 * max d e) (A (perturb p g δ) g) :=
  trig_mono (trig_A (trig_perturb hp hg δ) hg) (by omega)

@[simp] theorem perturb_zero (p g : ℝ → ℝ) : perturb p g 0 = p := by
  funext t
  simp [perturb]

/-- The varying coefficient is smooth jointly in the parameter and time. -/
theorem contDiff_A_perturb (hp : Trig d p) (hg : Trig e g) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => A (perturb p g z.1) g z.2) := by
  simp only [A, deriv_perturb hp hg, perturb]
  have hpc := trig_contDiff hp
  have hgc := trig_contDiff hg
  have hpd := trig_contDiff (trig_deriv hp)
  have hgd := trig_contDiff (trig_deriv hg)
  fun_prop

/-- The defining formula for the cubic coefficient gives the solution 1/p. -/
theorem hasDerivAt_reciprocal (hp : Trig d p) (hpos : ∀ t, 0 < p t) (g : ℝ → ℝ)
    (t : ℝ) :
    HasDerivAt (fun u => 1 / p u) (abel (A p g) g t (1 / p t)) t := by
  have hne := (hpos t).ne'
  have he : abel (A p g) g t (1 / p t) = -deriv p t / p t ^ 2 := by
    unfold abel A
    field_simp
    ring
  rw [he]
  simp only [one_div]
  exact (trig_differentiable hp t).hasDerivAt.inv hne

open Filter Topology

/-- Positivity is stable uniformly in time since the pair (p,g) has compact range. -/
theorem eventually_perturb_pos (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t, 0 < perturb p g δ t := by
  have hper : Function.Periodic (fun t => (p t, g t)) (2 * π) := by
    intro t
    simp only [trig_periodic hp t, trig_periodic hg t]
  have hc := hper.compact_of_continuous (by positivity)
    ((trig_contDiff hp).continuous.prodMk (trig_contDiff hg).continuous)
  have hu : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ Set.range (fun t => (p t, g t)), 0 < y.1 + δ * y.2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨t, rfl⟩
    have hcont : Continuous (fun z : ℝ × ℝ × ℝ => z.2.1 + z.1 * z.2.2) := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hpos t))
  exact hu.mono fun δ hδ t => hδ _ ⟨t, rfl⟩

end Coefficients

section PerturbationIntegral

open Filter Topology

variable {d e : ℕ} {p g : ℝ → ℝ}

/-- The logarithmic derivative integrates to zero over a turn, leaving only
the term in g in the variational exponent for the reciprocal coordinate. -/
theorem integral_A_div_sq (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t) (b : ℝ) :
    (∫ t in b..b + 2 * π, A p g t / p t ^ 2) = -(∫ t in b..b + 2 * π, g t / p t) := by
  have hc := (trig_contDiff hp).continuous
  have hd : Continuous (fun t => deriv p t / p t) :=
    (trig_contDiff (trig_deriv hp)).continuous.div hc (fun t => (hpos t).ne')
  have hg' : Continuous (fun t => g t / p t) :=
    (trig_contDiff hg).continuous.div hc (fun t => (hpos t).ne')
  have hlog : (∫ t in b..b + 2 * π, deriv p t / p t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (trig_differentiable hp t).hasDerivAt.log (hpos t).ne')
      (hd.intervalIntegrable _ _), trig_periodic hp b, sub_self]
  have he (t : ℝ) : A p g t / p t ^ 2 = -(deriv p t / p t + g t / p t) := by
    have hne := (hpos t).ne'
    unfold A
    field_simp
  simp only [he]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
    (hd.intervalIntegrable _ _) (hg'.intervalIntegrable _ _), hlog, zero_add]

/-- Differentiation of the integral in the multiplier of the distinguished graph.
For all sufficiently small parameters the denominator stays above p/2. -/
theorem hasDerivAt_integral_perturb (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t)
    (b : ℝ) :
    HasDerivAt (fun δ => ∫ t in b..b + 2 * π, g t / perturb p g δ t)
      (-(∫ t in b..b + 2 * π, g t ^ 2 / p t ^ 2)) 0 := by
  let s := {δ : ℝ | ∀ t, p t / 2 ≤ perturb p g δ t}
  have hhalf : ∀ t, 0 < p t / 2 := fun t => half_pos (hpos t)
  have hs : s ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [eventually_perturb_pos (trig_div_const hp 2) hg hhalf] with δ hδ
    intro t
    specialize hδ t
    unfold perturb at *
    linarith
  have hden : ∀ δ ∈ s, ∀ t, 0 < perturb p g δ t :=
    fun δ hδ t => (hhalf t).trans_le (hδ t)
  let F := fun δ t => g t / perturb p g δ t
  let F' := fun δ t => -(g t ^ 2 / perturb p g δ t ^ 2)
  let bound := fun t => g t ^ 2 / (p t / 2) ^ 2
  have hpc := (trig_contDiff hp).continuous
  have hgc := (trig_contDiff hg).continuous
  have hc : ∀ δ ∈ s, Continuous (F δ) := fun δ hδ =>
    hgc.div (trig_contDiff (trig_perturb hp hg δ)).continuous (fun t => (hden δ hδ t).ne')
  have hc' : Continuous (F' 0) := by
    simp only [F', perturb, zero_mul, add_zero]
    exact ((hgc.pow 2).div (hpc.pow 2) (fun t => pow_ne_zero 2 (hpos t).ne')).neg
  have hb : Continuous bound :=
    (hgc.pow 2).div ((hpc.div_const 2).pow 2) (fun t => pow_ne_zero 2 (hhalf t).ne')
  have hd : HasDerivAt (fun δ => ∫ t in b..b + 2 * π, F δ t)
      (∫ t in b..b + 2 * π, F' 0 t) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound) hs ?_
      ((hc 0 (mem_of_mem_nhds hs)).intervalIntegrable _ _)
      hc'.aestronglyMeasurable ?_ (hb.intervalIntegrable _ _) ?_).2
    · exact (eventually_mem_set.mpr hs).mono fun δ hδ => (hc δ hδ).aestronglyMeasurable
    · refine Eventually.of_forall fun t _ δ hδ => ?_
      dsimp only [F', bound]
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hhalf t))
        (pow_le_pow_left₀ (hhalf t).le (hδ t) 2)
    · refine Eventually.of_forall fun t _ δ hδ => ?_
      have h : HasDerivAt (fun x => perturb p g x t) (g t) δ := by
        simpa [perturb] using ((hasDerivAt_id' δ).mul_const (g t)).const_add (p t)
      simpa [F, F', sq, neg_div] using
        (hasDerivAt_const δ (g t)).fun_div h (hden δ hδ t).ne'
  simpa only [F, F', perturb_zero, intervalIntegral.integral_neg] using hd

/-- A nonzero value of g occurs on every full turn by periodicity. -/
theorem integral_sq_div_pos (hp : Trig d p) (hg : Trig e g) (hpos : ∀ t, 0 < p t)
    (hne : ∃ t, g t ≠ 0) (b : ℝ) :
    0 < ∫ t in b..b + 2 * π, g t ^ 2 / p t ^ 2 := by
  have hlen : b < b + 2 * π := lt_add_of_pos_right _ (by positivity)
  refine intervalIntegral.integral_pos hlen ?_ (fun _ _ => by positivity) ?_
  · exact (((trig_contDiff hg).continuous.pow 2).div ((trig_contDiff hp).continuous.pow 2)
      (fun t => pow_ne_zero 2 (hpos t).ne')).continuousOn
  · obtain ⟨t, ht⟩ := hne
    have hm : g t ∈ Set.range g := Set.mem_range_self t
    rw [← (trig_periodic hg).image_uIcc (by positivity) b, Set.uIcc_of_le hlen.le] at hm
    obtain ⟨u, hu, he⟩ := hm
    exact ⟨u, hu, div_pos (sq_pos_of_ne_zero (he ▸ ht)) (sq_pos_of_pos (hpos u))⟩

/-- Every sufficiently small nonzero perturbation makes the multiplier integral
nonzero, including when the unperturbed integral vanishes. -/
theorem eventually_integral_perturb_ne_zero (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) (hne : ∃ t, g t ≠ 0) (b : ℝ) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), (∫ t in b..b + 2 * π, g t / perturb p g δ t) ≠ 0 := by
  let I := fun δ => ∫ t in b..b + 2 * π, g t / perturb p g δ t
  have hd := hasDerivAt_integral_perturb hp hg hpos b
  by_cases h : I 0 = 0
  · have hne' := (neg_lt_zero.mpr (integral_sq_div_pos hp hg hpos hne b)).ne
    filter_upwards [hd.tendsto_slope.eventually_ne hne'] with δ hδ
    change slope I 0 δ ≠ 0 at hδ
    intro hzero
    exact hδ (by simp [slope, h, show I δ = 0 from hzero])
  · exact (hd.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem eventually_exp_integral_A_ne_one (hp : Trig d p) (hg : Trig e g)
    (hpos : ∀ t, 0 < p t) (hne : ∃ t, g t ≠ 0) (b : ℝ) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      exp (∫ t in b..b + 2 * π, A (perturb p g δ) g t / perturb p g δ t ^ 2) ≠ 1 := by
  filter_upwards [(eventually_perturb_pos hp hg hpos).filter_mono nhdsWithin_le_nhds,
    eventually_integral_perturb_ne_zero hp hg hpos hne b] with δ hδ hne'
  rw [integral_A_div_sq (trig_perturb hp hg δ) hg hδ b, Ne, Real.exp_eq_one_iff, neg_eq_zero]
  exact hne'

end PerturbationIntegral

end Periodic.Profile
