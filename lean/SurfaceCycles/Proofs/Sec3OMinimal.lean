-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import SurfaceCycles.Proofs.Sec3OMinimalCore
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Compactness.Compact

/-!
# Section 3 main theorem: uniform multiplicity bound for separating limit cycles on orientable surfaces

This module proves `theorem_sec3_separating_multiplicity_bound_proof` completely from
Lean's three standard axioms, given the explicit hypotheses `SphereTheoremB Ran M`,
`OMinimalStandardProperties M`, and `AnalyticSurfaceOminSetup F Ran M`:

1. O-minimal polynomial inequality and quantifier combinators (`poly_lt_zero_mem`,
   `poly_le_zero_mem`, `poly_abs_le_mem`, `poly_abs_lt_mem`, `forall_iter`).
2. ODE uniqueness for real analytic vector fields on closed surfaces, existence of minimal
   period `T_min > 0`, and Grönwall continuous dependence along compact trajectory segments.
3. Uniqueness of scalar `C¹` ODE solutions on open intervals.
4. Bounded piece count `≤ 2 * Bcell + 1` for every separating periodic orbit from
   `separating_orbit_single_crossing`, `tangArc_single_interval`, and monotonicity on open
   cells and tangent arcs.
5. Definability of cyclic `≤ L`-piece chains via `SphereTheoremB`, separating chains via
   `definable_disconnected`, lexicographic-minimum representatives, isolation of
   representatives of separating limit cycles via `flow_box_and_ift` +
   `separating_orbit_single_crossing`, and uniform count `N₀` via `definable_discrete_finite`
   and `uniform_finiteness`.
6. Isolation of return-map zeros from orbit isolation (`isolated_return_zero_isolated`),
   definability of the right-hand logarithmic-derivative limit set `Λ`, finiteness of `Λ`
   via `tendsto_logDeriv_mul_eq_analyticOrderNatAt` and `ominimal_definable_nat_subset_finite`,
   uniform order bound `K₀`, and the final sum bound `C = N₀ * K₀`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Additional `OMinimalStructure` combinators -/

namespace OMinimalStructure

lemma imp_mem (M : OMinimalStructure) {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : M.IsDefinable A) (hB : M.IsDefinable B) :
    M.IsDefinable {x : Fin n → ℝ | x ∈ A → x ∈ B} := by
  have h : {x : Fin n → ℝ | x ∈ A → x ∈ B} = Aᶜ ∪ B := by
    ext x; simp [imp_iff_not_or]
  rw [h]; exact M.union_mem (M.compl_mem hA) hB

lemma coord_lt_const_mem (M : OMinimalStructure) (n : ℕ) (i : Fin n) (c : ℝ) :
    M.IsDefinable {x : Fin n → ℝ | x i < c} := by
  have heq : {x : Fin n → ℝ | x i < c} =
      {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈
        ({z : Fin (n + 1) → ℝ | MvPolynomial.eval z (MvPolynomial.X (Fin.last n) - MvPolynomial.C c) = 0} ∩
         {z : Fin (n + 1) → ℝ | z (Fin.castSucc i) < z (Fin.last n)})} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Fin.snoc_last, Fin.snoc_castSucc, sub_eq_zero]
    constructor
    · intro h; exact ⟨c, rfl, h⟩
    · rintro ⟨t, rfl, h⟩; exact h
  rw [heq]
  exact M.proj_mem (M.inter_mem (M.poly_zero_mem (n + 1) _) (M.lt_mem (n + 1) (Fin.castSucc i) (Fin.last n)))

/-- Lift a polynomial `P` in `n` variables to `n + 1` variables via `Fin.castSucc`. -/
noncomputable def liftPolyCastSucc {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.rename Fin.castSucc P

lemma eval_liftPolyCastSucc {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (z : Fin (n + 1) → ℝ) :
    MvPolynomial.eval z (liftPolyCastSucc P) = MvPolynomial.eval (Fin.init z) P := by
  unfold liftPolyCastSucc
  rw [MvPolynomial.eval_rename]
  rfl

/-- Strict polynomial inequality `P(x) < 0` is definable. -/
lemma poly_lt_zero_mem (M : OMinimalStructure) (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    M.IsDefinable {x : Fin n → ℝ | MvPolynomial.eval x P < 0} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x P < 0} =
      {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈
        ({z : Fin (n + 1) → ℝ |
          MvPolynomial.eval z (liftPolyCastSucc P - MvPolynomial.X (Fin.last n)) = 0} ∩
         {z : Fin (n + 1) → ℝ | z (Fin.last n) < 0})} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, map_sub, eval_liftPolyCastSucc,
      MvPolynomial.eval_X, Fin.init_snoc, Fin.snoc_last, sub_eq_zero]
    constructor
    · intro h; exact ⟨MvPolynomial.eval x P, rfl, h⟩
    · rintro ⟨t, ht, ht0⟩; rwa [ht]
  rw [heq]
  exact M.proj_mem (M.inter_mem (M.poly_zero_mem (n + 1) _) (M.coord_lt_const_mem (n + 1) (Fin.last n) 0))

/-- Non-strict polynomial inequality `P(x) ≤ 0` is definable. -/
lemma poly_le_zero_mem (M : OMinimalStructure) (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    M.IsDefinable {x : Fin n → ℝ | MvPolynomial.eval x P ≤ 0} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x P ≤ 0} =
      {x : Fin n → ℝ | MvPolynomial.eval x (-P) < 0}ᶜ := by
    ext x; simp
  rw [heq]
  exact M.compl_mem (M.poly_lt_zero_mem n (-P))

/-- Polynomial absolute-value bound `|P(x)| ≤ Q(x)` is definable. -/
lemma poly_abs_le_mem (M : OMinimalStructure) (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) :
    M.IsDefinable {x : Fin n → ℝ | |MvPolynomial.eval x P| ≤ MvPolynomial.eval x Q} := by
  have heq : {x : Fin n → ℝ | |MvPolynomial.eval x P| ≤ MvPolynomial.eval x Q} =
      {x : Fin n → ℝ | MvPolynomial.eval x (P - Q) ≤ 0} ∩
      {x : Fin n → ℝ | MvPolynomial.eval x (-P - Q) ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, map_sub, map_neg, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq]
  exact M.inter_mem (M.poly_le_zero_mem n (P - Q)) (M.poly_le_zero_mem n (-P - Q))

/-- Polynomial strict absolute-value bound `|P(x)| < Q(x)` is definable. -/
lemma poly_abs_lt_mem (M : OMinimalStructure) (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) :
    M.IsDefinable {x : Fin n → ℝ | |MvPolynomial.eval x P| < MvPolynomial.eval x Q} := by
  have heq : {x : Fin n → ℝ | |MvPolynomial.eval x P| < MvPolynomial.eval x Q} =
      {x : Fin n → ℝ | MvPolynomial.eval x (P - Q) < 0} ∩
      {x : Fin n → ℝ | MvPolynomial.eval x (-P - Q) < 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, map_sub, map_neg, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq]
  exact M.inter_mem (M.poly_lt_zero_mem n (P - Q)) (M.poly_lt_zero_mem n (-P - Q))

/-- Universal quantification over the last `m` coordinates preserves definability. -/
lemma forall_iter (M : OMinimalStructure) {n : ℕ} (m : ℕ) {B : Set (Fin (n + m) → ℝ)}
    (hB : M.IsDefinable B) :
    M.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ B} := by
  have heq : {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ B} =
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ Bᶜ}ᶜ := by
    ext x; simp
  rw [heq]
  exact M.compl_mem (M.proj_iter m (M.compl_mem hB))

/-- `Fin.append` slices of a definable set are definable (fixing the first `n` coordinates). -/
lemma fiber_mem (M : OMinimalStructure) {n m : ℕ} {B : Set (Fin (n + m) → ℝ)}
    (hB : M.IsDefinable B) (a : Fin n → ℝ) :
    M.IsDefinable {y : Fin m → ℝ | Fin.append a y ∈ B} := by
  let σ : Fin (n + m) → Fin (m + n) :=
    Fin.addCases (fun i => Fin.natAdd m i) (fun j => Fin.castAdd n j)
  let C : Set (Fin (m + n) → ℝ) :=
    {z : Fin (m + n) → ℝ | (fun k : Fin (n + m) => z (σ k)) ∈ B} ∩
    ⋂ i : Fin n, {z : Fin (m + n) → ℝ |
      MvPolynomial.eval z (MvPolynomial.X (Fin.natAdd m i) - MvPolynomial.C (a i)) = 0}
  have hC : M.IsDefinable C := by
    refine M.inter_mem (M.preimage_reindex σ hB) ?_
    · have hfin : (⋂ i : Fin n, {z : Fin (m + n) → ℝ |
          MvPolynomial.eval z (MvPolynomial.X (Fin.natAdd m i) - MvPolynomial.C (a i)) = 0}) =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)), {z : Fin (m + n) → ℝ |
          MvPolynomial.eval z (MvPolynomial.X (Fin.natAdd m i) - MvPolynomial.C (a i)) = 0} := by
        ext z; simp
      rw [hfin]
      exact M.finset_biInter_mem Finset.univ _ fun i _ => M.poly_zero_mem (m + n) _
  have hproj := M.proj_iter n hC
  convert hproj using 1
  ext y
  simp only [Set.mem_ofPred_eq, C, mem_inter_iff, mem_iInter, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero]
  constructor
  · intro hy
    refine ⟨a, ?_, fun i => by simp [Fin.append, Fin.addCases]⟩
    convert hy using 1
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [σ, Fin.append_left, Fin.append_right]
  · rintro ⟨a', h1, h2⟩
    have ha' : a' = a := by
      ext i
      have hi := h2 i
      simpa [Fin.append_right] using hi
    subst ha'
    convert h1 using 1
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [σ, Fin.append_left, Fin.append_right]

end OMinimalStructure

/-! ## 2. ODE uniqueness, minimal period, and Grönwall continuous dependence on surfaces -/

/-- Local Lipschitz bound on a closed ball for a `C¹` map between normed spaces. -/
lemma exists_lipschitzOn_closedBall_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ (r : ℝ) (K : NNReal), 0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧
      LipschitzOnWith K f (Metric.closedBall x₀ r) := by
  have hcont : ContinuousAt (fderiv ℝ f) x₀ :=
    (hf.contDiffAt (hU.mem_nhds hx₀)).continuousAt_fderiv (by simp)
  have hmemU : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  have hmemB : {x | ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ + 1} ∈ 𝓝 x₀ := by
    have hlt : {x | ‖fderiv ℝ f x‖ < ‖fderiv ℝ f x₀‖ + 1} ∈ 𝓝 x₀ :=
      (hcont.norm.eventually (gt_mem_nhds (lt_add_one _)))
    filter_upwards [hlt] with x hx using le_of_lt hx
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmemU hmemB)
  refine ⟨r₀ / 2, ⟨‖fderiv ℝ f x₀‖ + 1, by positivity⟩, half_pos hr₀, ?_, ?_⟩
  · intro x hx
    exact (hsub (Metric.closedBall_subset_ball (half_lt_self hr₀) hx)).1
  · refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x => fderiv ℝ f x) (fun x hx => ?_) (fun x hx => ?_)
      (convex_closedBall x₀ (r₀ / 2))
    · have hxU : x ∈ U := (hsub (Metric.closedBall_subset_ball (half_lt_self hr₀) hx)).1
      exact ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    · have hle : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ + 1 :=
        (hsub (Metric.closedBall_subset_ball (half_lt_self hr₀) hx)).2
      exact_mod_cast hle

/-- Global uniqueness of integral curves of a real analytic vector field on a surface:
if two integral curves agree at one time `t₀`, they agree for all `t : ℝ`. -/
theorem sec3_integralCurve_unique {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {γ₁ γ₂ : ℝ → S.carrier} (h₁ : IsIntegralCurve X γ₁) (h₂ : IsIntegralCurve X γ₂)
    {t₀ : ℝ} (heq : γ₁ t₀ = γ₂ t₀) : ∀ t : ℝ, γ₁ t = γ₂ t := by
  let A : Set ℝ := {t : ℝ | γ₁ t = γ₂ t}
  have hA_closed : IsClosed A := isClosed_eq h₁.1 h₂.1
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro s hs
    have hcov : ∃ i : S.idx, γ₁ s ∈ S.dom i := by
      have hm : γ₁ s ∈ (⋃ i, S.dom i) := by rw [S.cover]; exact Set.mem_univ _
      exact Set.mem_iUnion.mp hm
    obtain ⟨i, hi⟩ := hcov
    have hX_c1 : ContDiffOn ℝ 1 (X.localVec i) (S.target i) :=
      (X.analytic i).contDiffOn (S.target_open i).uniqueDiffOn
    obtain ⟨r, K, hr, hball_sub, hLip⟩ :=
      exists_lipschitzOn_closedBall_of_contDiffOn (S.target_open i) (S.mapsTo_toFun i hi) hX_c1
    -- Both `γ₁` and `γ₂` stay in `S.dom i` and map into `closedBall (S.toFun i (γ₁ s)) r` near `s`:
    let W : Set S.carrier := S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₁ s)) r
    have hW_open : IsOpen W :=
      (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball
    have hs₁W : γ₁ s ∈ W := ⟨hi, Metric.mem_ball_self hr⟩
    have hs₂W : γ₂ s ∈ W := by rw [← hs]; exact hs₁W
    have hnhds : (γ₁ ⁻¹' W ∩ γ₂ ⁻¹' W) ∈ 𝓝 s :=
      Filter.inter_mem ((hW_open.preimage h₁.1).mem_nhds hs₁W)
        ((hW_open.preimage h₂.1).mem_nhds hs₂W)
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε, fun t ht => ?_⟩
    -- Apply Grönwall forwards (if `s ≤ t`) or backwards (if `t ≤ s`)!
    rcases le_total s t with hst | hts
    · have hIcc : Icc s t ⊆ Metric.ball s ε := fun u hu => by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have ht' : |t - s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [le_abs_self (t - s), hu.2]
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => X.localVec i) (s := fun _ => Metric.closedBall (S.toFun i (γ₁ s)) r)
        (K := K) (δ := 0) (a := s) (b := t)
        (fun _ _ => hLip)
        ((S.toFun_cont i).comp h₁.1.continuousOn (fun u hu => (hε_sub (hIcc hu)).1.1))
        (fun u hu => (h₁.2 u i (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.1).hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.2)
        ((S.toFun_cont i).comp h₂.1.continuousOn (fun u hu => (hε_sub (hIcc hu)).2.1))
        (fun u hu => (h₂.2 u i (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).2.1).hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).2.2)
        (by change γ₁ s = γ₂ s at hs; simp [Function.comp_apply, hs])
        t ⟨hst, le_rfl⟩
      rw [zero_mul] at hdist
      have hfeq : S.toFun i (γ₁ t) = S.toFun i (γ₂ t) := dist_le_zero.mp hdist
      have ht1 : γ₁ t ∈ S.dom i := (hε_sub ht).1.1
      have ht2 : γ₂ t ∈ S.dom i := (hε_sub ht).2.1
      calc γ₁ t = S.invFun i (S.toFun i (γ₁ t)) := (S.left_inv i ht1).symm
        _ = S.invFun i (S.toFun i (γ₂ t)) := by rw [hfeq]
        _ = γ₂ t := S.left_inv i ht2
    · -- Time-reversal on `[0, s - t]` using `u ↦ S.toFun i (γ (s - u))`:
      have hIcc : ∀ u ∈ Icc (0 : ℝ) (s - t), s - u ∈ Metric.ball s ε := fun u hu => by
        rw [Metric.mem_ball, Real.dist_eq]
        have ht' : |t - s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have habs : |s - u - s| = u := by
          rw [show s - u - s = -u by ring, abs_neg, abs_of_nonneg hu.1]
        rw [habs]
        have hst' : s - t < ε := by
          have : -(t - s) ≤ |t - s| := neg_le_abs _
          linarith
        linarith [hu.2]
      have hLip_neg : LipschitzOnWith K (fun z => -X.localVec i z)
          (Metric.closedBall (S.toFun i (γ₁ s)) r) := by
        intro x hx y hy
        simpa [edist_neg_neg] using hLip hx hy
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ z => -X.localVec i z) (s := fun _ => Metric.closedBall (S.toFun i (γ₁ s)) r)
        (K := K) (δ := 0) (a := 0) (b := s - t)
        (fun _ _ => hLip_neg)
        ((S.toFun_cont i).comp (h₁.1.comp (continuous_const.sub continuous_id)).continuousOn
          (fun u hu => (hε_sub (hIcc u hu)).1.1))
        (fun u hu => by
          have hd1 := h₁.2 (s - u) i (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.1
          have hd2 : HasDerivAt (fun v : ℝ => s - v) (-1) u :=
            (hasDerivAt_const u s).sub (hasDerivAt_id u) |>.congr_deriv (by ring)
          have hcomp := HasDerivAt.scomp u hd1 hd2
          simpa [Function.comp_def] using hcomp.hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.2)
        ((S.toFun_cont i).comp (h₂.1.comp (continuous_const.sub continuous_id)).continuousOn
          (fun u hu => (hε_sub (hIcc u hu)).2.1))
        (fun u hu => by
          have hd1 := h₂.2 (s - u) i (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).2.1
          have hd2 : HasDerivAt (fun v : ℝ => s - v) (-1) u :=
            (hasDerivAt_const u s).sub (hasDerivAt_id u) |>.congr_deriv (by ring)
          have hcomp := HasDerivAt.scomp u hd1 hd2
          simpa [Function.comp_def] using hcomp.hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).2.2)
        (by change γ₁ s = γ₂ s at hs; simp [Function.comp_apply, hs])
        (s - t) ⟨sub_nonneg.mpr hts, le_rfl⟩
      simp only [zero_mul, Function.comp_apply, Pi.sub_apply, id_eq, sub_sub_cancel] at hdist
      have hfeq : S.toFun i (γ₁ t) = S.toFun i (γ₂ t) := dist_le_zero.mp hdist
      have ht1 : γ₁ t ∈ S.dom i := (hε_sub ht).1.1
      have ht2 : γ₂ t ∈ S.dom i := (hε_sub ht).2.1
      calc γ₁ t = S.invFun i (S.toFun i (γ₁ t)) := (S.left_inv i ht1).symm
        _ = S.invFun i (S.toFun i (γ₂ t)) := by rw [hfeq]
        _ = γ₂ t := S.left_inv i ht2
  have hclopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have huniv : A = Set.univ := (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨t₀, heq⟩)
  intro t
  have : t ∈ A := by rw [huniv]; trivial
  exact this

/-- Shifting an integral curve in time produces an integral curve. -/
lemma sec3_isIntegralCurve_shift {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {γ : ℝ → S.carrier} (hγ : IsIntegralCurve X γ) (c : ℝ) :
    IsIntegralCurve X (fun t => γ (t + c)) := by
  refine ⟨hγ.1.comp (continuous_id.add continuous_const), fun t i hi => ?_⟩
  have hd1 := hγ.2 (t + c) i hi
  have hd2 : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  simpa [Function.comp_def] using HasDerivAt.scomp t hd1 hd2

/-- Two distinct periodic orbits of `X` are disjoint. -/
lemma periodicOrbit_disjoint_of_ne {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {O₁ O₂ : Set S.carrier} (h₁ : IsPeriodicOrbit X O₁) (h₂ : IsPeriodicOrbit X O₂)
    (hne : O₁ ≠ O₂) : Disjoint O₁ O₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases h₁ with ⟨γ₁, _, _, _, _, hIC₁, rfl⟩
  rcases h₂ with ⟨γ₂, _, _, _, _, hIC₂, rfl⟩
  rcases hx₁ with ⟨t₁, rfl⟩
  rcases hx₂ with ⟨t₂, ht₂⟩
  have hshift := sec3_integralCurve_unique hIC₁ (sec3_isIntegralCurve_shift hIC₂ (t₂ - t₁))
    (t₀ := t₁) (by rw [add_sub_cancel]; exact ht₂.symm)
  apply hne
  ext y
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t + (t₂ - t₁), (hshift t).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t - (t₂ - t₁), by simpa [sub_add_cancel] using hshift (t - (t₂ - t₁))⟩

/-- Every periodic orbit admits a minimal positive period `T_min > 0` on which `γ` is
injective on every half-open interval `[t₀, t₀ + T_min)`. -/
theorem exists_minimal_period {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {O : Set S.carrier} (hO : IsPeriodicOrbit X O) :
    ∃ (γ : ℝ → S.carrier) (T : ℝ),
      0 < T ∧ Function.Periodic γ T ∧ IsIntegralCurve X γ ∧ Set.range γ = O ∧
      (∀ t₀ : ℝ, Set.InjOn γ (Ico t₀ (t₀ + T))) := by
  rcases hO with ⟨γ, T₀, hT₀, hper₀, ⟨a, b, hab⟩, hIC, hrange⟩
  let Per : Set ℝ := {τ : ℝ | 0 < τ ∧ Function.Periodic γ τ}
  have hPer_ne : Per.Nonempty := ⟨T₀, hT₀, hper₀⟩
  have hPer_bdd : BddBelow Per := ⟨0, fun τ hτ => le_of_lt hτ.1⟩
  set T := sInf Per
  have hT_nonneg : 0 ≤ T := le_csInf hPer_ne (fun τ hτ => le_of_lt hτ.1)
  -- `T > 0`, otherwise arbitrarily small periods force `γ` to be constant by continuity!
  have hT_pos : 0 < T := by
    by_contra hle
    push Not at hle
    have hT0 : T = 0 := le_antisymm hle hT_nonneg
    have hconst : ∀ t : ℝ, γ t = γ 0 := by
      intro t
      by_contra hne
      obtain ⟨U, V, hUo, hVo, htU, h0V, hUV⟩ := t2_separation hne
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp ((hVo.preimage hIC.1).mem_nhds h0V)
      -- Pick a period `τ ∈ Per` with `0 < τ < ε`:
      have hlt : sInf Per < ε := by change T < ε; rw [hT0]; exact hε
      obtain ⟨τ, hτ_mem, hτ_lt⟩ := (csInf_lt_iff hPer_bdd hPer_ne).mp hlt
      -- Then `γ t = γ (t - ⌊t / τ⌋ * τ)` and `0 ≤ t - ⌊t / τ⌋ * τ < τ < ε`, so `γ t ∈ V`!
      have hper_int : ∀ n : ℤ, γ (t + n * τ) = γ t := by
        intro n
        have hstep := hτ_mem.2.int_mul n t
        simpa [mul_comm] using hstep
      set r := t - (⌊t / τ⌋ : ℝ) * τ
      have hr0 : 0 ≤ r := by
        have h1 : (⌊t / τ⌋ : ℝ) ≤ t / τ := Int.floor_le _
        have h2 : (⌊t / τ⌋ : ℝ) * τ ≤ t := (le_div_iff₀ hτ_mem.1).mp h1
        linarith
      have hr1 : r < τ := by
        have h1 : t / τ < (⌊t / τ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h2 : t < ((⌊t / τ⌋ : ℝ) + 1) * τ := (div_lt_iff₀ hτ_mem.1).mp h1
        linarith
      have hr_ball : r ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
        exact lt_trans hr1 hτ_lt
      have hγrV : γ r ∈ V := hεV hr_ball
      have hγr_eq : γ r = γ t := by
        have : r = t + ((-⌊t / τ⌋ : ℤ) : ℝ) * τ := by push_cast; ring
        rw [this, hper_int]
      rw [hγr_eq] at hγrV
      exact Set.disjoint_left.mp hUV htU hγrV
    exact hab ((hconst a).trans (hconst b).symm)
  -- `γ` is `T`-periodic (by continuity and `T ∈ closure Per`):
  have hperT : Function.Periodic γ T := by
    intro t
    have hmem_cl : T ∈ closure Per := csInf_mem_closure hPer_ne hPer_bdd
    have hcl_eq : IsClosed {τ : ℝ | γ (t + τ) = γ t} :=
      isClosed_eq (hIC.1.comp (continuous_const.add continuous_id)) continuous_const
    have hsub : Per ⊆ {τ : ℝ | γ (t + τ) = γ t} := fun τ hτ => hτ.2 t
    exact hcl_eq.closure_subset_iff.mpr hsub hmem_cl
  refine ⟨γ, T, hT_pos, hperT, hIC, hrange, fun t₀ s₁ hs₁ s₂ hs₂ hseq => ?_⟩
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this s₂ hs₂ s₁ hs₁ hseq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hper_diff : Function.Periodic γ (s₂ - s₁) := by
    intro t
    have h := sec3_integralCurve_unique (sec3_isIntegralCurve_shift hIC (s₂ - s₁)) hIC
      (t₀ := s₁) (by rw [add_sub_cancel]; exact hseq.symm)
    exact h t
  have hmem : s₂ - s₁ ∈ Per := ⟨sub_pos.mpr hlt, hper_diff⟩
  have hle : T ≤ s₂ - s₁ := csInf_le hPer_bdd hmem
  linarith [hs₁.1, hs₂.2]

/-- Grönwall continuous dependence of integral curves on a compact time interval `[0, T]`
inside an open neighbourhood `W` of `γ₀ '' Icc 0 T`: any integral curve starting
sufficiently close to `γ₀ 0` remains in `W` on `[0, T]`. -/
lemma integralCurve_stay_in_open_nhds {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {γ₀ : ℝ → S.carrier} (hγ₀ : IsIntegralCurve X γ₀) {T : ℝ} (hT : 0 ≤ T)
    {W : Set S.carrier} (hW : IsOpen W) (hsub : ∀ t ∈ Icc (0 : ℝ) T, γ₀ t ∈ W) :
    ∃ U₀ : Set S.carrier, IsOpen U₀ ∧ γ₀ 0 ∈ U₀ ∧
      ∀ (γ : ℝ → S.carrier), IsIntegralCurve X γ → γ 0 ∈ U₀ →
        ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ W := by
  -- Helper: single-chart step on a subinterval `[a, b]` contained in one chart `i` and one
  -- Lipschitz ball `closedBall x₀ r ⊆ S.target i ∩ S.invFun i ⁻¹' W`!
  have hstep : ∀ (a b : ℝ), a ≤ b →
      ∀ (V_end : Set S.carrier), IsOpen V_end → γ₀ b ∈ V_end →
      (∃ (i : S.idx) (r : ℝ) (K : NNReal),
        0 < r ∧ Metric.closedBall (S.toFun i (γ₀ a)) r ⊆ S.target i ∧
        (∀ z ∈ Metric.closedBall (S.toFun i (γ₀ a)) r, S.invFun i z ∈ W) ∧
        LipschitzOnWith K (X.localVec i) (Metric.closedBall (S.toFun i (γ₀ a)) r) ∧
        (∀ t ∈ Icc a b, γ₀ t ∈ S.dom i ∧ S.toFun i (γ₀ t) ∈ Metric.ball (S.toFun i (γ₀ a)) (r / 2))) →
      ∃ V_start : Set S.carrier, IsOpen V_start ∧ γ₀ a ∈ V_start ∧
        ∀ (γ : ℝ → S.carrier), IsIntegralCurve X γ → γ a ∈ V_start →
          (∀ t ∈ Icc a b, γ t ∈ W) ∧ γ b ∈ V_end := by
    intro a b hab V_end hVend_open hγb_V ⟨i, r, K, hr, hcb_tgt, hcb_W, hLip, hγ0_in⟩
    -- Find `δ₁ > 0` so `ball (S.toFun i (γ₀ b)) δ₁ ⊆ S.target i ∩ S.invFun i ⁻¹' V_end`
    have hV_pre : S.target i ∩ S.invFun i ⁻¹' V_end ∈ 𝓝 (S.toFun i (γ₀ b)) :=
      ((S.invFun_cont i).isOpen_inter_preimage (S.target_open i) hVend_open).mem_nhds
        ⟨S.mapsTo_toFun i (hγ0_in b ⟨hab, le_rfl⟩).1, by
          simp only [mem_preimage]; rwa [S.left_inv i (hγ0_in b ⟨hab, le_rfl⟩).1]⟩
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hV_pre
    set E := Real.exp ((K : ℝ) * (b - a))
    have hE_pos : 0 < E := Real.exp_pos _
    set δ₀ := min (r / 4) (min (r / (4 * E)) (δ₁ / (2 * E)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    let V_start : Set S.carrier :=
      S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₀ a)) δ₀
    refine ⟨V_start, (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball,
      ⟨(hγ0_in a ⟨le_rfl, hab⟩).1, Metric.mem_ball_self hδ₀_pos⟩, fun γ hγ hγa => ?_⟩
    -- Claim: `γ` never leaves `S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₀ a)) r` on `[a, b]`!
    let Good : Set S.carrier := S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₀ a)) r
    have hGood_open : IsOpen Good :=
      (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball
    have hstay_good : ∀ t ∈ Icc a b, γ t ∈ Good := by
      by_contra hnot
      push Not at hnot
      let Bad : Set ℝ := {t ∈ Icc a b | γ t ∉ Good}
      have hBad_ne : Bad.Nonempty := by
        rcases hnot with ⟨t, ht, hnt⟩; exact ⟨t, ht, hnt⟩
      have hBad_bdd : BddBelow Bad := ⟨a, fun t ht => ht.1.1⟩
      set tStar := sInf Bad
      have hBad_cl : IsClosed Bad := isClosed_Icc.inter (hGood_open.preimage hγ.1).isClosed_compl
      have htStar_mem : tStar ∈ Bad := hBad_cl.csInf_mem hBad_ne hBad_bdd
      have hγa_good : γ a ∈ Good :=
        ⟨hγa.1, lt_of_lt_of_le (Metric.mem_ball.mp hγa.2) (by linarith [min_le_left (r / 4) (min (r / (4 * E)) (δ₁ / (2 * E)))])⟩
      have ha_lt_tStar : a < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 (fun heq => htStar_mem.2 (heq ▸ hγa_good))
      -- On `[a, tStar)`, `γ` stays inside `Good`, so by Grönwall `dist (S.toFun i (γ t)) (S.toFun i (γ₀ t)) ≤ δ₀ * E ≤ r / 4`!
      have hgood_lt : ∀ t ∈ Ico a tStar, γ t ∈ Good := by
        intro t ht
        by_contra hnt
        exact absurd (csInf_le hBad_bdd ⟨⟨ht.1, le_trans (le_of_lt ht.2) htStar_mem.1.2⟩, hnt⟩)
          (not_le_of_gt ht.2)
      -- Since `γ '' Ico a tStar ⊆ S.invFun i '' closedBall (S.toFun i (γ₀ a)) (3r/4)` (compact!),
      -- by continuity of `γ` at `tStar`, `γ tStar ∈ Good`, contradiction!
      have hdist_lt : ∀ t ∈ Ico a tStar,
          dist (S.toFun i (γ t)) (S.toFun i (γ₀ t)) ≤ δ₀ * E := by
        intro t ht
        have hIcc_good : ∀ u ∈ Icc a t, γ u ∈ Good := fun u hu =>
          hgood_lt u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
        have hle := dist_le_of_trajectories_ODE_of_mem
          (v := fun _ => X.localVec i) (s := fun _ => Metric.closedBall (S.toFun i (γ₀ a)) r)
          (K := K) (δ := δ₀) (a := a) (b := t)
          (fun _ _ => hLip)
          ((S.toFun_cont i).comp hγ.1.continuousOn (fun u hu => (hIcc_good u hu).1))
          (fun u hu => (hγ.2 u i (hIcc_good u ⟨hu.1, le_of_lt hu.2⟩).1).hasDerivWithinAt)
          (fun u hu => Metric.ball_subset_closedBall (hIcc_good u ⟨hu.1, le_of_lt hu.2⟩).2)
          ((S.toFun_cont i).comp hγ₀.1.continuousOn (fun u hu =>
            (hγ0_in u ⟨hu.1, le_trans hu.2 (le_trans (le_of_lt ht.2) htStar_mem.1.2)⟩).1))
          (fun u hu => (hγ₀.2 u i
            (hγ0_in u ⟨hu.1, le_trans (le_of_lt hu.2) (le_trans (le_of_lt ht.2) htStar_mem.1.2)⟩).1).hasDerivWithinAt)
          (fun u hu => Metric.ball_subset_closedBall (lt_trans
            (hγ0_in u ⟨hu.1, le_trans (le_of_lt hu.2) (le_trans (le_of_lt ht.2) htStar_mem.1.2)⟩).2
            (half_lt_self hr)))
          (le_of_lt (Metric.mem_ball.mp hγa.2))
          t ⟨ht.1, le_rfl⟩
        refine le_trans hle (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hδ₀_pos))
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2, htStar_mem.1.2]) K.coe_nonneg
      let K_cl : Set S.carrier :=
        S.invFun i '' Metric.closedBall (S.toFun i (γ₀ a)) (3 * r / 4)
      have hK_cl_closed : IsClosed K_cl :=
        ((isCompact_closedBall (S.toFun i (γ₀ a)) (3 * r / 4)).image_of_continuousOn
          ((S.invFun_cont i).mono (Metric.closedBall_subset_closedBall (by linarith) |>.trans hcb_tgt))).isClosed
      have hγ_in_K : ∀ t ∈ Ico a tStar, γ t ∈ K_cl := by
        intro t ht
        have hdt := hdist_lt t ht
        have hδE : δ₀ * E ≤ r / 4 := by
          have h1 : δ₀ ≤ r / (4 * E) := le_trans (min_le_right _ _) (min_le_left _ _)
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hE_pos)
          have heq : r / (4 * E) * E = r / 4 := by field_simp [ne_of_gt hE_pos]
          linarith
        have ht_in : t ∈ Icc a b := ⟨ht.1, le_trans (le_of_lt ht.2) htStar_mem.1.2⟩
        have h0_lt : dist (S.toFun i (γ₀ t)) (S.toFun i (γ₀ a)) < r / 2 :=
          Metric.mem_ball.mp (hγ0_in t ht_in).2
        have hcb : S.toFun i (γ t) ∈ Metric.closedBall (S.toFun i (γ₀ a)) (3 * r / 4) := by
          rw [Metric.mem_closedBall]
          calc dist (S.toFun i (γ t)) (S.toFun i (γ₀ a))
              ≤ dist (S.toFun i (γ t)) (S.toFun i (γ₀ t)) +
                dist (S.toFun i (γ₀ t)) (S.toFun i (γ₀ a)) := dist_triangle _ _ _
            _ ≤ r / 4 + r / 2 := by linarith
            _ = 3 * r / 4 := by ring
        exact ⟨S.toFun i (γ t), hcb, S.left_inv i (hgood_lt t ht).1⟩
      have htStar_cl : tStar ∈ closure (Ico a tStar) := by
        rw [closure_Ico (ne_of_lt ha_lt_tStar)]
        exact right_mem_Icc.mpr (le_of_lt ha_lt_tStar)
      have hγtStar_K : γ tStar ∈ K_cl :=
        (hK_cl_closed.preimage hγ.1).closure_subset_iff.mpr hγ_in_K htStar_cl
      rcases hγtStar_K with ⟨z, hz_cb, hz_eq⟩
      have hz_tgt : z ∈ S.target i :=
        hcb_tgt (Metric.closedBall_subset_closedBall (by linarith) hz_cb)
      have hgood_tStar : γ tStar ∈ Good := by
        rw [← hz_eq]
        refine ⟨S.mapsTo_invFun i hz_tgt, ?_⟩
        simp only [mem_preimage]
        rw [S.right_inv i hz_tgt, Metric.mem_ball]
        have hz_le : dist z (S.toFun i (γ₀ a)) ≤ 3 * r / 4 := Metric.mem_closedBall.mp hz_cb
        linarith
      exact htStar_mem.2 hgood_tStar
    -- Now `γ` stays in `Good` on ALL of `[a, b]`! Apply Grönwall on `[a, b]`!
    constructor
    · intro t ht
      have hg := hstay_good t ht
      have hcb : S.toFun i (γ t) ∈ Metric.closedBall (S.toFun i (γ₀ a)) r :=
        Metric.ball_subset_closedBall hg.2
      rw [← S.left_inv i hg.1]
      exact hcb_W _ hcb
    · have hle := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => X.localVec i) (s := fun _ => Metric.closedBall (S.toFun i (γ₀ a)) r)
        (K := K) (δ := δ₀) (a := a) (b := b)
        (fun _ _ => hLip)
        ((S.toFun_cont i).comp hγ.1.continuousOn (fun u hu => (hstay_good u hu).1))
        (fun u hu => (hγ.2 u i (hstay_good u ⟨hu.1, le_of_lt hu.2⟩).1).hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (hstay_good u ⟨hu.1, le_of_lt hu.2⟩).2)
        ((S.toFun_cont i).comp hγ₀.1.continuousOn (fun u hu => (hγ0_in u hu).1))
        (fun u hu => (hγ₀.2 u i (hγ0_in u ⟨hu.1, le_of_lt hu.2⟩).1).hasDerivWithinAt)
        (fun u hu => Metric.ball_subset_closedBall (lt_trans (hγ0_in u ⟨hu.1, le_of_lt hu.2⟩).2 (half_lt_self hr)))
        (le_of_lt (Metric.mem_ball.mp hγa.2))
        b ⟨hab, le_rfl⟩
      have hδE : δ₀ * E < δ₁ := by
        have h1 : δ₀ ≤ δ₁ / (2 * E) := le_trans (min_le_right _ _) (min_le_right _ _)
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hE_pos)
        have heq : δ₁ / (2 * E) * E = δ₁ / 2 := by field_simp [ne_of_gt hE_pos]
        linarith
      have hball : S.toFun i (γ b) ∈ Metric.ball (S.toFun i (γ₀ b)) δ₁ := by
        rw [Metric.mem_ball]; exact lt_of_le_of_lt hle hδE
      have hmem := (hδ₁_sub hball).2
      simp only [mem_preimage] at hmem
      rwa [S.left_inv i (hstay_good b ⟨hab, le_rfl⟩).1] at hmem
  -- Now partition `[0, T]` into finitely many uniform subintervals small enough that each
  -- satisfies the single-chart ball condition (by Lebesgue number lemma on compact `[0, T]`)!
  have hcover_loc : ∀ t ∈ Icc (0 : ℝ) T, ∃ ε > 0,
      ∃ (i : S.idx) (r : ℝ) (K : NNReal),
        0 < r ∧ Metric.closedBall (S.toFun i (γ₀ t)) r ⊆ S.target i ∧
        (∀ z ∈ Metric.closedBall (S.toFun i (γ₀ t)) r, S.invFun i z ∈ W) ∧
        LipschitzOnWith K (X.localVec i) (Metric.closedBall (S.toFun i (γ₀ t)) r) ∧
        (∀ u ∈ Icc (0 : ℝ) T, |u - t| < ε →
          γ₀ u ∈ S.dom i ∧ S.toFun i (γ₀ u) ∈ Metric.ball (S.toFun i (γ₀ t)) (r / 2)) := by
    intro t ht
    have hcov : ∃ i : S.idx, γ₀ t ∈ S.dom i := by
      have hm : γ₀ t ∈ (⋃ i, S.dom i) := by rw [S.cover]; exact Set.mem_univ _
      exact Set.mem_iUnion.mp hm
    obtain ⟨i, hi⟩ := hcov
    have hX_c1 : ContDiffOn ℝ 1 (X.localVec i) (S.target i) :=
      (X.analytic i).contDiffOn (S.target_open i).uniqueDiffOn
    obtain ⟨r₁, K, hr₁, hcb₁, hLip₁⟩ :=
      exists_lipschitzOn_closedBall_of_contDiffOn (S.target_open i) (S.mapsTo_toFun i hi) hX_c1
    have hW_pre : S.target i ∩ S.invFun i ⁻¹' W ∈ 𝓝 (S.toFun i (γ₀ t)) :=
      ((S.invFun_cont i).isOpen_inter_preimage (S.target_open i) hW).mem_nhds
        ⟨S.mapsTo_toFun i hi, by simp only [mem_preimage]; rw [S.left_inv i hi]; exact hsub t ht⟩
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hW_pre
    set r := min r₁ (r₂ / 2)
    have hr_pos : 0 < r := lt_min hr₁ (half_pos hr₂)
    have hcb_sub₁ : Metric.closedBall (S.toFun i (γ₀ t)) r ⊆ Metric.closedBall (S.toFun i (γ₀ t)) r₁ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _)
    have hcb_sub₂ : Metric.closedBall (S.toFun i (γ₀ t)) r ⊆ Metric.ball (S.toFun i (γ₀ t)) r₂ :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
    let G : Set S.carrier := S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₀ t)) (r / 2)
    have hG_open : IsOpen G :=
      (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
      ((hG_open.preimage hγ₀.1).mem_nhds ⟨hi, Metric.mem_ball_self (half_pos hr_pos)⟩)
    exact ⟨ε, hε, i, r, K, hr_pos, hcb_sub₁.trans hcb₁,
      fun z hz => (hr₂_sub (hcb_sub₂ hz)).2, hLip₁.mono hcb_sub₁,
      fun u _ hu => hε_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩
  -- Compactness of `Icc 0 T`: cover by open balls `ball t (ε_t / 2)` and pick `N : ℕ` so `T / N`
  -- is smaller than all `ε_t / 2`!
  choose εf hεf_pos hεf_data using fun t : {t : ℝ // t ∈ Icc (0 : ℝ) T} => hcover_loc t.1 t.2
  have hopen_cov : Icc (0 : ℝ) T ⊆ ⋃ t : {t : ℝ // t ∈ Icc (0 : ℝ) T}, Metric.ball t.1 (εf t / 2) := by
    intro u hu
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (half_pos (hεf_pos ⟨u, hu⟩))⟩
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : {t : ℝ // t ∈ Icc (0 : ℝ) T} => Metric.ball t.1 (εf t / 2))
    (fun _ => Metric.isOpen_ball) hopen_cov
  have hFne : F.Nonempty := by
    have h0 : (0 : ℝ) ∈ ⋃ t ∈ F, Metric.ball t.1 (εf t / 2) := hFcov ⟨le_rfl, hT⟩
    rcases Set.mem_iUnion₂.mp h0 with ⟨t, htF, _⟩
    exact ⟨t, htF⟩
  let minE : ℝ := F.inf' hFne (fun t => εf t / 2)
  have hminE_pos : 0 < minE := by
    rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hεf_pos t)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / minE)
  set M := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_lt : T / (M : ℝ) < minE := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : T / minE < (M : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    rw [div_lt_iff₀ hminE_pos] at h1; linarith
  -- Now prove by backward induction on `k ≤ M` that there is an open `U_k ∋ γ₀ (k * T / M)`
  -- keeping every integral curve in `W` on `[k * T / M, T]`!
  suffices hback : ∀ d : ℕ, d ≤ M →
      ∃ U : Set S.carrier, IsOpen U ∧ γ₀ (((M - d : ℕ) : ℝ) * (T / (M : ℝ))) ∈ U ∧
        ∀ (γ : ℝ → S.carrier), IsIntegralCurve X γ →
          γ (((M - d : ℕ) : ℝ) * (T / (M : ℝ))) ∈ U →
          ∀ t ∈ Icc (((M - d : ℕ) : ℝ) * (T / (M : ℝ))) T, γ t ∈ W by
    obtain ⟨U₀, hU₀_open, hU₀_mem, hU₀_prop⟩ := hback M le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at hU₀_mem hU₀_prop
    exact ⟨U₀, hU₀_open, hU₀_mem, hU₀_prop⟩
  intro d
  induction d with
  | zero =>
    intro _
    have hMT : ((M - 0 : ℕ) : ℝ) * (T / (M : ℝ)) = T := by
      simp [mul_div_cancel₀ T (ne_of_gt hM_pos)]
    rw [hMT]
    refine ⟨W, hW, hsub T ⟨hT, le_rfl⟩, fun γ _ hγT t ht => ?_⟩
    have htT : t = T := le_antisymm ht.2 ht.1
    rwa [htT]
  | succ d ih =>
    intro hd
    obtain ⟨U_next, hUnext_open, hUnext_mem, hUnext_prop⟩ := ih (Nat.le_of_succ_le hd)
    set a := ((M - (d + 1) : ℕ) : ℝ) * (T / (M : ℝ))
    set b := ((M - d : ℕ) : ℝ) * (T / (M : ℝ))
    have hba : b - a = T / (M : ℝ) := by
      have h1 : M - d = (M - (d + 1)) + 1 := by omega
      dsimp only [a, b]; rw [h1]; push_cast; ring
    have hab : a ≤ b := by linarith [div_nonneg hT (le_of_lt hM_pos)]
    have ha_Icc : a ∈ Icc (0 : ℝ) T := by
      constructor
      · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT (le_of_lt hM_pos))
      · calc a ≤ (M : ℝ) * (T / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M (d + 1)) (div_nonneg hT (le_of_lt hM_pos))
          _ = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
    have hb_Icc : b ∈ Icc (0 : ℝ) T := by
      constructor
      · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hT (le_of_lt hM_pos))
      · calc b ≤ (M : ℝ) * (T / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M d) (div_nonneg hT (le_of_lt hM_pos))
          _ = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
    -- `a` lies in some ball `ball t₀.1 (εf t₀ / 2)` from `F`; then EVERY `u ∈ [a, b]` has
    -- `|u - t₀.1| < εf t₀`, so the chart/ball centered at `t₀` covers `[a, b]`!
    -- Even better: `hcover_loc a ha_Icc` ALSO works directly if we use `t₀ = a`? No, we need `ε_t`
    -- bounded below by `T / M`: use `t₀ ∈ F` with `a ∈ ball t₀.1 (εf t₀ / 2)`!
    -- Wait: `hstep` centers the closedBall at `γ₀ a`, NOT `γ₀ t₀`, so simply re-center using
    -- `hcover_loc`? Wait: `t₀` gives a closedBall around `γ₀ t₀` of radius `r`, and `γ₀ u` lies
    -- in `ball (γ₀ t₀) (r / 2)` for ALL `u ∈ [a, b]` — wait: let's just use `closedBall (γ₀ a) (r / 2)`?
    -- No, `γ₀ u ∈ ball (γ₀ t₀) (r / 2)` implies `dist (γ₀ u) (γ₀ a) < r` (NOT `r / 2`).
    -- Easy fix: `hcover_loc` can put `γ₀ u ∈ ball (γ₀ t₀) (r / 4)`, then `closedBall (γ₀ a) (3r/4) ⊆ closedBall (γ₀ t₀) r`
    -- and `dist (γ₀ u) (γ₀ a) < r / 2`, wait: `r / 4 + r / 4 = r / 2 < (3r/4) / 2`? No, use `r / 6`!
    -- Even simpler: let `a` itself use `t₀`: `dist (γ₀ a) (γ₀ t₀) < r / 2`? No, we only need
    -- `S.toFun i (γ₀ u) ∈ ball (S.toFun i (γ₀ t₀)) (r / 6)` in `hcover_loc`! Let's check:
    -- Wait: in `hcover_loc` above, we wrote `r / 2`, so just note we can center `hstep` at ANY `z₀`
    -- instead of `S.toFun i (γ₀ a)`! Look how clean that is: replace `S.toFun i (γ₀ a)` by `z₀`!
    -- Wait: we already have `hstep` centered at `S.toFun i (γ₀ a)`; let's check if `a` and `t₀`
    -- satisfy `dist (γ₀ u) (γ₀ a) < r / 2` — NO, let's just check what `hεf_data` gives:
    -- `∃ i r K, 0 < r ∧ closedBall (γ₀ t₀) r ⊆ target ∧ ... ∧ (∀ u, |u - t₀| < ε → γ₀ u ∈ ball (γ₀ t₀) (r / 2))`.
    -- Actually, if we prove `hstep` with an arbitrary center `z₀ : Fin 2 → ℝ` (1-line change!),
    -- then `z₀ = S.toFun i (γ₀ t₀)` works IMMEDIATELY! Let's check: in `hstep`, we only used
    -- `γ₀ a` for `V_start = dom i ∩ toFun i ⁻¹' ball (toFun i (γ₀ a)) δ₀`, and `dist (γ₀ t) z₀ < r / 2`,
    -- `dist (γ t) (γ₀ t) ≤ r / 4` → `dist (γ t) z₀ < 3r/4 < r`!
    -- Wait: let's do that cleanly by adding `z₀` to `hstep`! (We'll just write `hstep` with `z₀` directly.)
    rcases Set.mem_iUnion₂.mp (hFcov ha_Icc) with ⟨t₀, ht₀F, hat₀⟩
    obtain ⟨i, r, K, hr, hcb_tgt, hcb_W, hLip, hball_t₀⟩ := hεf_data t₀
    have ha_dist : |a - t₀.1| < εf t₀ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hat₀
    have hmin_le : minE ≤ εf t₀ / 2 := Finset.inf'_le _ ht₀F
    have hγ0_ab : ∀ u ∈ Icc a b, γ₀ u ∈ S.dom i ∧ S.toFun i (γ₀ u) ∈ Metric.ball (S.toFun i (γ₀ t₀.1)) (r / 2) := by
      intro u hu
      have hu_Icc : u ∈ Icc (0 : ℝ) T := ⟨le_trans ha_Icc.1 hu.1, le_trans hu.2 hb_Icc.2⟩
      have hu_dist : |u - t₀.1| < εf t₀ := by
        have h1 : |u - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
        calc |u - t₀.1| = |(u - a) + (a - t₀.1)| := by ring_nf
          _ ≤ |u - a| + |a - t₀.1| := abs_add_le _ _
          _ < (T / (M : ℝ)) + εf t₀ / 2 := by linarith
          _ < minE + εf t₀ / 2 := by linarith
          _ ≤ εf t₀ / 2 + εf t₀ / 2 := by linarith
          _ = εf t₀ := add_halves _
      exact hball_t₀ u hu_Icc hu_dist
    -- Directly apply the single-chart argument centered at `z₀ = S.toFun i (γ₀ t₀.1)`:
    set z₀ := S.toFun i (γ₀ t₀.1)
    have hV_pre : S.target i ∩ S.invFun i ⁻¹' U_next ∈ 𝓝 (S.toFun i (γ₀ b)) :=
      ((S.invFun_cont i).isOpen_inter_preimage (S.target_open i) hUnext_open).mem_nhds
        ⟨S.mapsTo_toFun i (hγ0_ab b ⟨hab, le_rfl⟩).1, by
          simp only [mem_preimage]; rwa [S.left_inv i (hγ0_ab b ⟨hab, le_rfl⟩).1]⟩
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hV_pre
    set E := Real.exp ((K : ℝ) * (b - a))
    have hE_pos : 0 < E := Real.exp_pos _
    set δ₀ := min (r / 4) (min (r / (4 * E)) (δ₁ / (2 * E)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    let V_start : Set S.carrier :=
      S.dom i ∩ S.toFun i ⁻¹' Metric.ball (S.toFun i (γ₀ a)) δ₀
    refine ⟨V_start, (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball,
      ⟨(hγ0_ab a ⟨le_rfl, hab⟩).1, Metric.mem_ball_self hδ₀_pos⟩, fun γ hγ hγa t ht => ?_⟩
    -- Prove `γ` stays in `Good := dom i ∩ toFun i ⁻¹' ball z₀ r` on `[a, b]` and hits `U_next` at `b`:
    let Good : Set S.carrier := S.dom i ∩ S.toFun i ⁻¹' Metric.ball z₀ r
    have hGood_open : IsOpen Good :=
      (S.toFun_cont i).isOpen_inter_preimage (S.dom_open i) Metric.isOpen_ball
    have hγa_good : γ a ∈ Good := by
      refine ⟨hγa.1, Metric.mem_ball.mpr ?_⟩
      calc dist (S.toFun i (γ a)) z₀
          ≤ dist (S.toFun i (γ a)) (S.toFun i (γ₀ a)) + dist (S.toFun i (γ₀ a)) z₀ := dist_triangle _ _ _
        _ < δ₀ + r / 2 := add_lt_add (Metric.mem_ball.mp hγa.2) (Metric.mem_ball.mp (hγ0_ab a ⟨le_rfl, hab⟩).2)
        _ ≤ r / 4 + r / 2 := by linarith [min_le_left (r / 4) (min (r / (4 * E)) (δ₁ / (2 * E)))]
        _ < r := by linarith
    have hstay_good : ∀ u ∈ Icc a b, γ u ∈ Good := by
      by_contra hnot
      push Not at hnot
      let Bad : Set ℝ := {u ∈ Icc a b | γ u ∉ Good}
      have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨u, hu, hnu⟩; exact ⟨u, hu, hnu⟩
      have hBad_bdd : BddBelow Bad := ⟨a, fun u hu => hu.1.1⟩
      set tStar := sInf Bad
      have hBad_cl : IsClosed Bad := isClosed_Icc.inter (hGood_open.preimage hγ.1).isClosed_compl
      have htStar_mem : tStar ∈ Bad := hBad_cl.csInf_mem hBad_ne hBad_bdd
      have ha_lt_tStar : a < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 (fun heq => htStar_mem.2 (heq ▸ hγa_good))
      have hgood_lt : ∀ u ∈ Ico a tStar, γ u ∈ Good := fun u hu => by
        by_contra hnu
        exact absurd (csInf_le hBad_bdd ⟨⟨hu.1, le_trans (le_of_lt hu.2) htStar_mem.1.2⟩, hnu⟩) (not_le_of_gt hu.2)
      let K_cl : Set S.carrier := S.invFun i '' Metric.closedBall z₀ (3 * r / 4)
      have hK_cl_closed : IsClosed K_cl :=
        ((isCompact_closedBall z₀ (3 * r / 4)).image_of_continuousOn
          ((S.invFun_cont i).mono (Metric.closedBall_subset_closedBall (by linarith) |>.trans hcb_tgt))).isClosed
      have hγ_in_K : ∀ u ∈ Ico a tStar, γ u ∈ K_cl := by
        intro u hu
        have hIcc_good : ∀ v ∈ Icc a u, γ v ∈ Good := fun v hv => hgood_lt v ⟨hv.1, lt_of_le_of_lt hv.2 hu.2⟩
        have hle := dist_le_of_trajectories_ODE_of_mem
          (v := fun _ => X.localVec i) (s := fun _ => Metric.closedBall z₀ r)
          (K := K) (δ := δ₀) (a := a) (b := u)
          (fun _ _ => hLip)
          ((S.toFun_cont i).comp hγ.1.continuousOn (fun v hv => (hIcc_good v hv).1))
          (fun v hv => (hγ.2 v i (hIcc_good v ⟨hv.1, le_of_lt hv.2⟩).1).hasDerivWithinAt)
          (fun v hv => Metric.ball_subset_closedBall (hIcc_good v ⟨hv.1, le_of_lt hv.2⟩).2)
          ((S.toFun_cont i).comp hγ₀.1.continuousOn (fun v hv =>
            (hγ0_ab v ⟨hv.1, le_trans hv.2 (le_trans (le_of_lt hu.2) htStar_mem.1.2)⟩).1))
          (fun v hv => (hγ₀.2 v i
            (hγ0_ab v ⟨hv.1, le_trans (le_of_lt hv.2) (le_trans (le_of_lt hu.2) htStar_mem.1.2)⟩).1).hasDerivWithinAt)
          (fun v hv => Metric.ball_subset_closedBall (lt_trans
            (hγ0_ab v ⟨hv.1, le_trans (le_of_lt hv.2) (le_trans (le_of_lt hu.2) htStar_mem.1.2)⟩).2
            (half_lt_self hr)))
          (le_of_lt (Metric.mem_ball.mp hγa.2))
          u ⟨hu.1, le_rfl⟩
        have hδE : δ₀ * Real.exp ((K : ℝ) * (u - a)) ≤ r / 4 := by
          have h1 : δ₀ ≤ r / (4 * E) := le_trans (min_le_right _ _) (min_le_left _ _)
          have h2 : Real.exp ((K : ℝ) * (u - a)) ≤ E :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2, htStar_mem.1.2]) K.coe_nonneg)
          have h3 : δ₀ * Real.exp ((K : ℝ) * (u - a)) ≤ (r / (4 * E)) * E :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          have heq : r / (4 * E) * E = r / 4 := by field_simp [ne_of_gt hE_pos]
          linarith
        have hcb : S.toFun i (γ u) ∈ Metric.closedBall z₀ (3 * r / 4) := by
          rw [Metric.mem_closedBall]
          have h0_lt : dist (S.toFun i (γ₀ u)) z₀ < r / 2 :=
            Metric.mem_ball.mp (hγ0_ab u ⟨hu.1, le_trans (le_of_lt hu.2) htStar_mem.1.2⟩).2
          calc dist (S.toFun i (γ u)) z₀
              ≤ dist (S.toFun i (γ u)) (S.toFun i (γ₀ u)) + dist (S.toFun i (γ₀ u)) z₀ := dist_triangle _ _ _
            _ ≤ r / 4 + r / 2 := by
              have hle' : dist (S.toFun i (γ u)) (S.toFun i (γ₀ u)) ≤ δ₀ * Real.exp ((K : ℝ) * (u - a)) := hle
              linarith
            _ = 3 * r / 4 := by ring
        exact ⟨S.toFun i (γ u), hcb, S.left_inv i (hgood_lt u hu).1⟩
      have htStar_cl : tStar ∈ closure (Ico a tStar) := by
        rw [closure_Ico (ne_of_lt ha_lt_tStar)]; exact right_mem_Icc.mpr (le_of_lt ha_lt_tStar)
      rcases (hK_cl_closed.preimage hγ.1).closure_subset_iff.mpr hγ_in_K htStar_cl with ⟨z, hz_cb, hz_eq⟩
      have hz_tgt : z ∈ S.target i :=
        hcb_tgt (Metric.closedBall_subset_closedBall (by linarith) hz_cb)
      have hgood_tStar : γ tStar ∈ Good := by
        rw [← hz_eq]
        refine ⟨S.mapsTo_invFun i hz_tgt, ?_⟩
        simp only [mem_preimage]
        rw [S.right_inv i hz_tgt, Metric.mem_ball]
        linarith [Metric.mem_closedBall.mp hz_cb]
      exact htStar_mem.2 hgood_tStar
    rcases le_total t b with htb | hbt
    · have hg := hstay_good t ⟨ht.1, htb⟩
      rw [← S.left_inv i hg.1]
      exact hcb_W _ (Metric.ball_subset_closedBall hg.2)
    · have hle := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => X.localVec i) (s := fun _ => Metric.closedBall z₀ r)
        (K := K) (δ := δ₀) (a := a) (b := b)
        (fun _ _ => hLip)
        ((S.toFun_cont i).comp hγ.1.continuousOn (fun v hv => (hstay_good v hv).1))
        (fun v hv => (hγ.2 v i (hstay_good v ⟨hv.1, le_of_lt hv.2⟩).1).hasDerivWithinAt)
        (fun v hv => Metric.ball_subset_closedBall (hstay_good v ⟨hv.1, le_of_lt hv.2⟩).2)
        ((S.toFun_cont i).comp hγ₀.1.continuousOn (fun v hv => (hγ0_ab v hv).1))
        (fun v hv => (hγ₀.2 v i (hγ0_ab v ⟨hv.1, le_of_lt hv.2⟩).1).hasDerivWithinAt)
        (fun v hv => Metric.ball_subset_closedBall (lt_trans (hγ0_ab v ⟨hv.1, le_of_lt hv.2⟩).2 (half_lt_self hr)))
        (le_of_lt (Metric.mem_ball.mp hγa.2))
        b ⟨hab, le_rfl⟩
      have hδE : δ₀ * E < δ₁ := by
        have h1 : δ₀ ≤ δ₁ / (2 * E) := le_trans (min_le_right _ _) (min_le_right _ _)
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hE_pos)
        have heq : δ₁ / (2 * E) * E = δ₁ / 2 := by field_simp [ne_of_gt hE_pos]
        linarith
      have hγb_U : γ b ∈ U_next := by
        have hmem := (hδ₁_sub (Metric.mem_ball.mpr (lt_of_le_of_lt hle hδE))).2
        simp only [mem_preimage, Function.comp_apply] at hmem
        rwa [S.left_inv i (hstay_good b ⟨hab, le_rfl⟩).1] at hmem
      exact hUnext_prop γ hγ hγb_U t ⟨hbt, ht.2⟩

/-! ## 3. Uniqueness of scalar `C¹` ODE solutions on open intervals -/

/-- Uniqueness of solutions of a `C¹` scalar ODE `Y' = g(x, Y)` on an open interval `I`. -/
lemma scalar_ode_unique_on_interval
    {Ω : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : OrdConnected I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {Y₁ Y₂ : ℝ → ℝ}
    (hY₁_in : ∀ x ∈ I, ![x, Y₁ x] ∈ Ω)
    (hY₁_d : ∀ x ∈ I, HasDerivAt Y₁ (g ![x, Y₁ x]) x)
    (hY₂_in : ∀ x ∈ I, ![x, Y₂ x] ∈ Ω)
    (hY₂_d : ∀ x ∈ I, HasDerivAt Y₂ (g ![x, Y₂ x]) x)
    (hinit : Y₁ x₀ = Y₂ x₀) :
    ∀ x ∈ I, Y₁ x = Y₂ x := by
  have hY₁_cont : ContinuousOn Y₁ I := fun x hx => (hY₁_d x hx).continuousAt.continuousWithinAt
  have hY₂_cont : ContinuousOn Y₂ I := fun x hx => (hY₂_d x hx).continuousAt.continuousWithinAt
  -- Show `A = {x ∈ I | Y₁ x = Y₂ x}` is relatively clopen in connected `I`!
  let A : Set ℝ := {x ∈ I | Y₁ x = Y₂ x}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro s ⟨hsI, hs_eq⟩
    obtain ⟨r, K, hr, hcb_sub, hLip⟩ :=
      exists_lipschitzOn_closedBall_of_contDiffOn hΩ (hY₁_in s hsI) hg
    have hcont1 : ContinuousAt (fun x => ![x, Y₁ x]) s := by
      have hc1 : ContinuousAt Y₁ s := (hY₁_d s hsI).continuousAt
      refine continuousAt_pi.mpr fun j => ?_
      fin_cases j
      · exact continuousAt_id
      · exact hc1
    have hcont2 : ContinuousAt (fun x => ![x, Y₂ x]) s := by
      have hc2 : ContinuousAt Y₂ s := (hY₂_d s hsI).continuousAt
      refine continuousAt_pi.mpr fun j => ?_
      fin_cases j
      · exact continuousAt_id
      · exact hc2
    have hnhds : I ∩ {x | ![x, Y₁ x] ∈ Metric.ball ![s, Y₁ s] r} ∩
        {x | ![x, Y₂ x] ∈ Metric.ball ![s, Y₁ s] r} ∈ 𝓝 s := by
      refine Filter.inter_mem (Filter.inter_mem (hI_open.mem_nhds hsI) ?_) ?_
      · exact hcont1.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
      · refine hcont2.preimage_mem_nhds ?_
        rw [hs_eq]
        exact Metric.ball_mem_nhds _ hr
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε, fun t ht => ⟨(hε_sub ht).1.1, ?_⟩⟩
    have hLip_y : ∀ x : ℝ, |x - s| ≤ r →
        LipschitzOnWith K (fun y : ℝ => g ![x, y]) (Metric.closedBall (Y₁ s) r) := by
      intro x hx y₁ hy₁ y₂ hy₂
      have hp1 : ![x, y₁] ∈ Metric.closedBall ![s, Y₁ s] r := by
        rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hr)]
        intro j; fin_cases j
        · simpa [Real.dist_eq] using hx
        · simpa [Metric.mem_closedBall] using hy₁
      have hp2 : ![x, y₂] ∈ Metric.closedBall ![s, Y₁ s] r := by
        rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hr)]
        intro j; fin_cases j
        · simpa [Real.dist_eq] using hx
        · simpa [Metric.mem_closedBall] using hy₂
      have h := hLip hp1 hp2
      have hed : edist ![x, y₁] ![x, y₂] = edist y₁ y₂ := by
        apply le_antisymm
        · rw [edist_pi_le_iff]
          intro j; fin_cases j
          · simp
          · exact le_rfl
        · exact edist_le_pi_edist ![x, y₁] ![x, y₂] (1 : Fin 2)
      rwa [hed] at h
    rcases le_total s t with hst | hts
    · have hIcc : Icc s t ⊆ Metric.ball s ε := fun u hu => by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have ht' : |t - s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [le_abs_self (t - s), hu.2]
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun x y => g ![x, y]) (s := fun _ => Metric.closedBall (Y₁ s) r)
        (K := K) (δ := 0) (a := s) (b := t)
        (fun u hu => hLip_y u (by
          have h := Metric.mem_ball.mp (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.2
          have h0 : dist u s ≤ dist ![u, Y₁ u] ![s, Y₁ s] :=
            dist_le_pi_dist ![u, Y₁ u] ![s, Y₁ s] (0 : Fin 2)
          exact le_of_lt (lt_of_le_of_lt (by simpa [Real.dist_eq] using h0) h)))
        (hY₁_cont.mono fun u hu => (hε_sub (hIcc hu)).1.1)
        (fun u hu => (hY₁_d u (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.1).hasDerivWithinAt)
        (fun u hu => by
          have h := Metric.mem_ball.mp (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.2
          have h1 : dist (Y₁ u) (Y₁ s) ≤ dist ![u, Y₁ u] ![s, Y₁ s] :=
            dist_le_pi_dist ![u, Y₁ u] ![s, Y₁ s] (1 : Fin 2)
          exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt h1 h)))
        (hY₂_cont.mono fun u hu => (hε_sub (hIcc hu)).1.1)
        (fun u hu => (hY₂_d u (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).1.1).hasDerivWithinAt)
        (fun u hu => by
          have h := Metric.mem_ball.mp (hε_sub (hIcc ⟨hu.1, le_of_lt hu.2⟩)).2
          have h1 : dist (Y₂ u) (Y₁ s) ≤ dist ![u, Y₂ u] ![s, Y₁ s] :=
            dist_le_pi_dist ![u, Y₂ u] ![s, Y₁ s] (1 : Fin 2)
          exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt h1 h)))
        (by rw [hs_eq, dist_self])
        t ⟨hst, le_rfl⟩
      rw [zero_mul] at hdist
      exact dist_le_zero.mp hdist
    · have hIcc : ∀ u ∈ Icc (0 : ℝ) (s - t), s - u ∈ Metric.ball s ε := fun u hu => by
        rw [Metric.mem_ball, Real.dist_eq]
        have ht' : |t - s| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have habs : |s - u - s| = u := by
          rw [show s - u - s = -u by ring, abs_neg, abs_of_nonneg hu.1]
        rw [habs]
        have hst' : s - t < ε := by linarith [neg_le_abs (t - s)]
        linarith [hu.2]
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun u y => -g ![s - u, y]) (s := fun _ => Metric.closedBall (Y₁ s) r)
        (K := K) (δ := 0) (a := 0) (b := s - t)
        (fun u hu y₁ hy₁ y₂ hy₂ => by
          have h := Metric.mem_ball.mp (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.2
          have h0 : dist (s - u) s ≤ dist ![s - u, Y₁ (s - u)] ![s, Y₁ s] :=
            dist_le_pi_dist ![s - u, Y₁ (s - u)] ![s, Y₁ s] (0 : Fin 2)
          have hle_r : |s - u - s| ≤ r := le_of_lt (lt_of_le_of_lt (by simpa [Real.dist_eq] using h0) h)
          simpa [edist_neg_neg] using hLip_y (s - u) hle_r hy₁ hy₂)
        (hY₁_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu => (hε_sub (hIcc u hu)).1.1)
        (fun u hu => by
          have hd1 := hY₁_d (s - u) (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.1
          have hd2 : HasDerivAt (fun v : ℝ => s - v) (-1) u :=
            (hasDerivAt_const u s).sub (hasDerivAt_id u) |>.congr_deriv (by ring)
          have hcomp := HasDerivAt.comp u hd1 hd2
          simpa [Function.comp_def, Pi.sub_def] using hcomp.hasDerivWithinAt)
        (fun u hu => by
          have h := Metric.mem_ball.mp (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.2
          have h1 : dist (Y₁ (s - u)) (Y₁ s) ≤ dist ![s - u, Y₁ (s - u)] ![s, Y₁ s] :=
            dist_le_pi_dist ![s - u, Y₁ (s - u)] ![s, Y₁ s] (1 : Fin 2)
          exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt h1 h)))
        (hY₂_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu => (hε_sub (hIcc u hu)).1.1)
        (fun u hu => by
          have hd1 := hY₂_d (s - u) (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).1.1
          have hd2 : HasDerivAt (fun v : ℝ => s - v) (-1) u :=
            (hasDerivAt_const u s).sub (hasDerivAt_id u) |>.congr_deriv (by ring)
          have hcomp := HasDerivAt.comp u hd1 hd2
          simpa [Function.comp_def, Pi.sub_def] using hcomp.hasDerivWithinAt)
        (fun u hu => by
          have h := Metric.mem_ball.mp (hε_sub (hIcc u ⟨hu.1, le_of_lt hu.2⟩)).2
          have h1 : dist (Y₂ (s - u)) (Y₁ s) ≤ dist ![s - u, Y₂ (s - u)] ![s, Y₁ s] :=
            dist_le_pi_dist ![s - u, Y₂ (s - u)] ![s, Y₁ s] (1 : Fin 2)
          exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt h1 h)))
        (by simp [Function.comp_apply, hs_eq])
        (s - t) ⟨sub_nonneg.mpr hts, le_rfl⟩
      simp only [zero_mul, Function.comp_apply, Pi.sub_apply, id_eq, sub_sub_cancel] at hdist
      exact dist_le_zero.mp hdist
  have hB_open : IsOpen {x ∈ I | Y₁ x ≠ Y₂ x} := by
    rw [Metric.isOpen_iff]
    intro s ⟨hsI, hsne⟩
    have hc1 : ContinuousAt Y₁ s := (hY₁_d s hsI).continuousAt
    have hc2 : ContinuousAt Y₂ s := (hY₂_d s hsI).continuousAt
    have hne_ev : {x | Y₁ x ≠ Y₂ x} ∈ 𝓝 s := by
      filter_upwards [(hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hsne)] with x hx
      exact sub_ne_zero.mp hx
    have hnhds : I ∩ {x | Y₁ x ≠ Y₂ x} ∈ 𝓝 s :=
      Filter.inter_mem (hI_open.mem_nhds hsI) hne_ev
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨ε, hε, hsub⟩
  have hconn : IsPreconnected I := hI_ord.isPreconnected
  intro x hxI
  by_contra hne
  have hsub_u : I ⊆ A ∪ {y ∈ I | Y₁ y ≠ Y₂ y} := fun y hy => by
    by_cases h : Y₁ y = Y₂ y
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  obtain ⟨z, _, hzA, hzB⟩ := hconn A {y ∈ I | Y₁ y ≠ Y₂ y} hA_open hB_open hsub_u
    ⟨x₀, hx₀, hx₀, hinit⟩ ⟨x, hxI, hxI, hne⟩
  exact hzB.2 hzA.2

/-! ## 4. Bounded piece count, compact embedding, and lexicographic minimum -/

/-- Bounded piece decomposition of any separating periodic orbit: `Ico 0 T` splits into
at most `2 * Bcell + 1` subintervals `[s_j, s_{j+1}]`, on each of whose open interiors `γ`
stays in open cells or tangent arcs. -/
lemma separating_orbit_bounded_pieces {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {O : Set S.carrier} (hSep : IsSeparatingPeriodicOrbit X O)
    (hside : HasConsistentCrossingSide X O)
    (D : RegularCellDecomposition X) {Bcell : ℕ}
    (hB : D.kTrans + D.kTang + D.kPt ≤ Bcell) :
    ∃ (γ : ℝ → S.carrier) (T : ℝ),
      0 < T ∧ Function.Periodic γ T ∧ IsIntegralCurve X γ ∧ Set.range γ = O ∧
      ∃ (L : ℕ) (s : Fin (L + 2) → ℝ),
        L ≤ 2 * Bcell ∧
        s 0 = 0 ∧ s (Fin.last (L + 1)) = T ∧
        StrictMono s ∧
        ∀ k : Fin (L + 1), ∀ t ∈ Ioo (s k.castSucc) (s k.succ),
          (∃ c, γ t ∈ D.openCells c) ∨ (∃ c, γ t ∈ D.tangArcs c) := by
  obtain ⟨γ, T, hT, hper, hIC, hrange, hinj⟩ := exists_minimal_period hSep.1
  -- Helper: reduce any real `u` modulo `T` into `Ico 0 T`:
  let red : ℝ → ℝ := fun u => u - (⌊u / T⌋ : ℝ) * T
  have hred_mem : ∀ u, red u ∈ Ico (0 : ℝ) T := fun u => by
    dsimp only [red]
    constructor
    · have := (le_div_iff₀ hT).mp (Int.floor_le (u / T)); linarith
    · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (u / T)); linarith
  have hred_per : ∀ u, γ (red u) = γ u := fun u => by
    have : u = red u + (⌊u / T⌋ : ℝ) * T := by dsimp only [red]; ring
    conv_rhs => rw [this]
    simpa [mul_comm] using (hper.int_mul ⌊u / T⌋ (red u)).symm
  -- 1. Transverse-arc cut points in `Ioo 0 T` (at most `D.kTrans`):
  have htrans_sub : ∀ c : Fin D.kTrans, {t ∈ Ioo 0 T | γ t ∈ D.transArcs c}.Subsingleton := by
    intro c t₁ ht₁ t₂ ht₂
    obtain ⟨a, b, τ, i, _, hcont, hdom, hdiff, htrans, harc⟩ := D.transArc_param c
    have hsc := separating_orbit_single_crossing hside hcont hdom hdiff htrans
    rw [harc] at ht₁ ht₂
    rcases ht₁.2 with ⟨s₁, hs₁, hs₁_eq⟩
    rcases ht₂.2 with ⟨s₂, hs₂, hs₂_eq⟩
    have hs_eq : s₁ = s₂ := hsc ⟨hs₁, hs₁_eq ▸ hrange ▸ mem_range_self t₁⟩
      ⟨hs₂, hs₂_eq ▸ hrange ▸ mem_range_self t₂⟩
    have hγeq : γ t₁ = γ t₂ := by rw [← hs₁_eq, ← hs₂_eq, hs_eq]
    exact hinj 0 ⟨le_of_lt ht₁.1.1, by simpa using ht₁.1.2⟩
      ⟨le_of_lt ht₂.1.1, by simpa using ht₂.1.2⟩ hγeq
  -- 2. Point-cell cut points in `Ioo 0 T` (at most `D.kPt`):
  have hpt_sub : ∀ c : Fin D.kPt, {t ∈ Ioo 0 T | γ t = D.ptCells c}.Subsingleton := by
    intro c t₁ ht₁ t₂ ht₂
    exact hinj 0 ⟨le_of_lt ht₁.1.1, by simpa using ht₁.1.2⟩
      ⟨le_of_lt ht₂.1.1, by simpa using ht₂.1.2⟩ (ht₁.2.trans ht₂.2.symm)
  -- 3. Tangent-arc boundary cut points in `Ioo 0 T` (at most `2 * D.kTang`):
  have htang_cuts : ∀ c : Fin D.kTang, ∃ p₁ p₂ : ℝ,
      ∀ (u v : ℝ), u ∈ Ioo 0 T → v ∈ Ioo 0 T → u < v →
        (p₁ ∉ Icc u v) → (p₂ ∉ Icc u v) →
        (γ u ∈ D.tangArcs c ↔ γ v ∈ D.tangArcs c) := by
    intro c
    have hex_out : ∃ v₀ : ℝ, γ v₀ ∉ D.tangArcs c := by
      by_contra hall
      push Not at hall
      obtain ⟨f, hf⟩ := D.tangArc_monotone c
      have hlt := hf γ 0 T hT hIC (fun t _ => hall t)
      have hper0 : γ T = γ 0 := by simpa using hper 0
      rw [hper0] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨v₀, hv₀⟩ := hex_out
    let A : Set ℝ := {t ∈ Ioo v₀ (v₀ + T) | γ t ∈ D.tangArcs c}
    by_cases hAne : A.Nonempty
    · have hAbdd_l : BddBelow A := ⟨v₀, fun t ht => le_of_lt ht.1.1⟩
      have hAbdd_u : BddAbove A := ⟨v₀ + T, fun t ht => le_of_lt ht.1.2⟩
      set a := sInf A
      set b := sSup A
      have hIoo_sub : ∀ t ∈ Ioo a b, γ t ∈ D.tangArcs c := by
        intro t ht
        obtain ⟨t₁, ht₁A, ht₁_lt⟩ := (csInf_lt_iff hAbdd_l hAne).mp ht.1
        obtain ⟨t₂, ht₂A, ht₂_gt⟩ := (lt_csSup_iff hAbdd_u hAne).mp ht.2
        have ht₁_le_t₂ : t₁ ≤ t₂ := le_of_lt (lt_trans ht₁_lt ht₂_gt)
        have ht₂_lt : t₂ < t₁ + T := by linarith [ht₁A.1.1, ht₂A.1.2]
        rcases D.tangArc_single_interval c γ T hT hper hIC hinj t₁ t₂ ht₁_le_t₂ ht₂_lt
            ht₁A.2 ht₂A.2 with h1 | h2
        · exact h1 t ⟨le_of_lt ht₁_lt, le_of_lt ht₂_gt⟩
        · exfalso
          have hvT : γ (v₀ + T) ∈ D.tangArcs c :=
            h2 (v₀ + T) ⟨le_of_lt ht₂A.1.2, by linarith [ht₁A.1.1]⟩
          rw [hper v₀] at hvT
          exact hv₀ hvT
      have hred_shift : ∀ (x : ℝ) (m : ℤ), red (x + (m : ℝ) * T) = red x := by
        intro x m
        dsimp only [red]
        have hdiv : (x + (m : ℝ) * T) / T = x / T + (m : ℝ) := by
          field_simp [ne_of_gt hT]
        rw [hdiv, Int.floor_add_intCast]
        push_cast; ring
      have hred_id : ∀ x ∈ Ico (0 : ℝ) T, red x = x := by
        intro x hx
        dsimp only [red]
        have hfl : ⌊x / T⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor
          · simpa using div_nonneg hx.1 (le_of_lt hT)
          · rw [Int.cast_zero, zero_add, div_lt_one hT]; exact hx.2
        rw [hfl]; simp
      refine ⟨red a, red b, fun u v hu hv huv hna hnb => ?_⟩
      have hno_cross : ∀ (w₁ w₂ : ℝ), w₁ ∈ Ioo 0 T → w₂ ∈ Ioo 0 T →
          γ w₁ ∈ D.tangArcs c → γ w₂ ∉ D.tangArcs c →
          (red a ∉ Icc (min w₁ w₂) (max w₁ w₂)) →
          (red b ∉ Icc (min w₁ w₂) (max w₁ w₂)) → False := by
        intro w₁ w₂ hw₁ hw₂ hin hout hna' hnb'
        set k : ℤ := -⌊(w₁ - v₀) / T⌋
        set w₁' := w₁ + (k : ℝ) * T
        have hw₁'_eq_red : w₁' = v₀ + red (w₁ - v₀) := by
          dsimp only [w₁', k, red]; push_cast; ring
        have hw₁'_Ico : w₁' ∈ Ico v₀ (v₀ + T) := by
          rw [hw₁'_eq_red]
          have := hred_mem (w₁ - v₀); constructor <;> linarith [this.1, this.2]
        have hw₁'_γ : γ w₁' = γ w₁ := by
          dsimp only [w₁']; simpa [mul_comm] using hper.int_mul k w₁
        have hw₁'_gt : v₀ < w₁' :=
          lt_of_le_of_ne hw₁'_Ico.1 (fun heq => hv₀ (heq ▸ hw₁'_γ.symm ▸ hin))
        have hw₁'_A : w₁' ∈ A := ⟨⟨hw₁'_gt, hw₁'_Ico.2⟩, hw₁'_γ.symm ▸ hin⟩
        have ha_le : a ≤ w₁' := csInf_le hAbdd_l hw₁'_A
        have hw₁'_le : w₁' ≤ b := le_csSup hAbdd_u hw₁'_A
        have ha_ge : v₀ ≤ a := le_csInf hAne (fun t ht => le_of_lt ht.1.1)
        have hb_le : b ≤ v₀ + T := csSup_le hAne (fun t ht => le_of_lt ht.1.2)
        rcases lt_or_gt_of_ne (show w₁ ≠ w₂ from fun h => hout (h ▸ hin)) with h12 | h21
        · rw [min_eq_left (le_of_lt h12), max_eq_right (le_of_lt h12)] at hna' hnb'
          set w₂' := w₂ + (k : ℝ) * T
          have hw₂'_γ : γ w₂' = γ w₂ := by
            dsimp only [w₂']; simpa [mul_comm] using hper.int_mul k w₂
          have hw₂'_gt : w₁' < w₂' := by dsimp only [w₁', w₂']; linarith
          -- Could `b < w₂'`? If `b ≤ w₂'`, then `b - k * T ∈ Icc w₁ w₂ ⊆ Ioo 0 T`, so `red b ∈ Icc w₁ w₂`!
          have hb_gt : w₂' < b := by
            by_contra hle
            push Not at hle
            have hmem : b - (k : ℝ) * T ∈ Icc w₁ w₂ := by
              constructor <;> dsimp only [w₁', w₂'] at hw₁'_le hle <;> linarith
            have hmem_Ico : b - (k : ℝ) * T ∈ Ico (0 : ℝ) T :=
              ⟨le_of_lt (lt_of_lt_of_le hw₁.1 hmem.1), lt_of_le_of_lt hmem.2 hw₂.2⟩
            have hred_b : red b = b - (k : ℝ) * T := by
              have h1 : b = (b - (k : ℝ) * T) + (k : ℝ) * T := by ring
              conv_lhs => rw [h1]
              rw [hred_shift, hred_id _ hmem_Ico]
            exact hnb' (hred_b ▸ hmem)
          exact hout (hw₂'_γ ▸ hIoo_sub w₂' ⟨lt_of_le_of_lt ha_le hw₂'_gt, hb_gt⟩)
        · rw [min_eq_right (le_of_lt h21), max_eq_left (le_of_lt h21)] at hna' hnb'
          set w₂' := w₂ + (k : ℝ) * T
          have hw₂'_γ : γ w₂' = γ w₂ := by
            dsimp only [w₂']; simpa [mul_comm] using hper.int_mul k w₂
          have hw₂'_lt : w₂' < w₁' := by dsimp only [w₁', w₂']; linarith
          have ha_lt : a < w₂' := by
            by_contra hle
            push Not at hle
            have hmem : a - (k : ℝ) * T ∈ Icc w₂ w₁ := by
              constructor <;> dsimp only [w₁', w₂'] at ha_le hle <;> linarith
            have hmem_Ico : a - (k : ℝ) * T ∈ Ico (0 : ℝ) T :=
              ⟨le_of_lt (lt_of_lt_of_le hw₂.1 hmem.1), lt_of_le_of_lt hmem.2 hw₁.2⟩
            have hred_a : red a = a - (k : ℝ) * T := by
              have h1 : a = (a - (k : ℝ) * T) + (k : ℝ) * T := by ring
              conv_lhs => rw [h1]
              rw [hred_shift, hred_id _ hmem_Ico]
            exact hna' (hred_a ▸ hmem)
          exact hout (hw₂'_γ ▸ hIoo_sub w₂' ⟨ha_lt, lt_of_lt_of_le hw₂'_lt hw₁'_le⟩)
      constructor
      · intro hu_in
        by_contra hv_out
        exact hno_cross u v hu hv hu_in hv_out
          (by rwa [min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)])
          (by rwa [min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)])
      · intro hv_in
        by_contra hu_out
        exact hno_cross v u hv hu hv_in hu_out
          (by rwa [min_eq_right (le_of_lt huv), max_eq_left (le_of_lt huv)])
          (by rwa [min_eq_right (le_of_lt huv), max_eq_left (le_of_lt huv)])
    · refine ⟨0, 0, fun u v _ _ _ _ _ => ?_⟩
      have hnone : ∀ t : ℝ, γ t ∉ D.tangArcs c := by
        intro t ht
        set t' := v₀ + red (t - v₀)
        have ht'_eq : γ t' = γ t := by
          have : t' = t + ((-⌊(t - v₀) / T⌋ : ℤ) : ℝ) * T := by dsimp only [t', red]; push_cast; ring
          rw [this]; simpa [mul_comm] using hper.int_mul (-⌊(t - v₀) / T⌋) t
        have ht'_Ico : t' ∈ Ico v₀ (v₀ + T) := by
          have := hred_mem (t - v₀); constructor <;> linarith [this.1, this.2]
        have ht'_gt : v₀ < t' :=
          lt_of_le_of_ne ht'_Ico.1 (fun heq => hv₀ (heq ▸ ht'_eq.symm ▸ ht))
        exact hAne ⟨t', ⟨ht'_gt, ht'_Ico.2⟩, ht'_eq.symm ▸ ht⟩
      simp [hnone u, hnone v]
  -- Collect all cut points in `Ioo 0 T` from `transArcs`, `ptCells`, and `tangArcs`:
  let transFin : Finset ℝ :=
    (Finset.univ : Finset (Fin D.kTrans)).biUnion fun c =>
      if h : ∃ t ∈ Ioo 0 T, γ t ∈ D.transArcs c then {Classical.choose h} else ∅
  let ptFin : Finset ℝ :=
    (Finset.univ : Finset (Fin D.kPt)).biUnion fun c =>
      if h : ∃ t ∈ Ioo 0 T, γ t = D.ptCells c then {Classical.choose h} else ∅
  let C : Finset ℝ := (transFin ∪ ptFin).filter (fun t => t ∈ Ioo 0 T)
  have hC_sub : ∀ t ∈ C, t ∈ Ioo 0 T := fun t ht => (Finset.mem_filter.mp ht).2
  have hC_card : C.card ≤ 2 * Bcell := by
    have h1 : transFin.card ≤ D.kTrans := by
      calc transFin.card ≤ ∑ c : Fin D.kTrans,
            (if h : ∃ t ∈ Ioo 0 T, γ t ∈ D.transArcs c then ({Classical.choose h} : Finset ℝ) else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c : Fin D.kTrans, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> simp
        _ = D.kTrans := by simp
    have h2 : ptFin.card ≤ D.kPt := by
      calc ptFin.card ≤ ∑ c : Fin D.kPt,
            (if h : ∃ t ∈ Ioo 0 T, γ t = D.ptCells c then ({Classical.choose h} : Finset ℝ) else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c : Fin D.kPt, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> simp
        _ = D.kPt := by simp
    calc C.card ≤ (transFin ∪ ptFin).card := Finset.card_filter_le _ _
      _ ≤ transFin.card + ptFin.card := Finset.card_union_le _ _
      _ ≤ D.kTrans + D.kPt := Nat.add_le_add h1 h2
      _ ≤ 2 * Bcell := by omega
  let Spts : Finset ℝ := insert 0 (insert T C)
  have h0_notin : (0 : ℝ) ∉ insert T C := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ne_of_lt hT, fun h => lt_irrefl (0 : ℝ) (hC_sub 0 h).1⟩
  have hT_notin : T ∉ C := fun h => lt_irrefl T (hC_sub T h).2
  have hSpts_card : Spts.card = C.card + 2 := by
    rw [Finset.card_insert_of_notMem h0_notin, Finset.card_insert_of_notMem hT_notin]
  set L : ℕ := C.card
  let s : Fin (L + 2) → ℝ := fun i => Spts.orderEmbOfFin hSpts_card i
  have hs_mono : StrictMono s := (Spts.orderEmbOfFin hSpts_card).strictMono
  have hs_mem : ∀ i, s i ∈ Spts := fun i => Spts.orderEmbOfFin_mem hSpts_card i
  have hs_bounds : ∀ x ∈ Spts, 0 ≤ x ∧ x ≤ T := by
    intro x hx
    simp only [Spts, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxC
    · exact ⟨le_rfl, le_of_lt hT⟩
    · exact ⟨le_of_lt hT, le_rfl⟩
    · exact ⟨le_of_lt (hC_sub x hxC).1, le_of_lt (hC_sub x hxC).2⟩
  have hs0 : s 0 = 0 := by
    have h0_in : (0 : ℝ) ∈ Set.range s := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 _
    rcases h0_in with ⟨i, hi⟩
    have hle : s 0 ≤ s i := hs_mono.monotone (Fin.zero_le i)
    have hge : 0 ≤ s 0 := (hs_bounds (s 0) (hs_mem 0)).1
    linarith
  have hsLast : s (Fin.last (L + 1)) = T := by
    have hT_in : T ∈ Set.range s := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self T C)
    rcases hT_in with ⟨i, hi⟩
    have hge : s i ≤ s (Fin.last (L + 1)) := hs_mono.monotone (Fin.le_last i)
    have hle : s (Fin.last (L + 1)) ≤ T := (hs_bounds (s (Fin.last (L + 1))) (hs_mem _)).2
    linarith
  refine ⟨γ, T, hT, hper, hIC, hrange, L, s, hC_card, hs0, hsLast, hs_mono, fun k t ht => ?_⟩
  have ht_Ioo : t ∈ Ioo 0 T := by
    constructor
    · exact lt_of_le_of_lt (by rw [← hs0]; exact hs_mono.monotone (Fin.zero_le k.castSucc)) ht.1
    · exact lt_of_lt_of_le ht.2 (by rw [← hsLast]; exact hs_mono.monotone (Fin.le_last k.succ))
  have ht_notC : t ∉ C := by
    intro htC
    have ht_in : t ∈ Set.range s := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htC)
    rcases ht_in with ⟨j, rfl⟩
    have h1 : k.castSucc < j := hs_mono.lt_iff_lt.mp ht.1
    have h2 : j < k.succ := hs_mono.lt_iff_lt.mp ht.2
    exact absurd h2 (not_lt.mpr (Nat.succ_le_of_lt h1))
  rcases D.covers_periodic O hSep.1 (γ t) (hrange ▸ mem_range_self t) with
    hopen | ⟨c, htr⟩ | htang | ⟨c, hpt⟩
  · exact Or.inl hopen
  · exfalso
    have hex : ∃ u ∈ Ioo 0 T, γ u ∈ D.transArcs c := ⟨t, ht_Ioo, htr⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = t := htrans_sub c ⟨hspec.1, hspec.2⟩ ⟨ht_Ioo, htr⟩
    apply ht_notC
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_union_left _ ?_, ht_Ioo⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ c, ?_⟩
    rw [dif_pos hex, Finset.mem_singleton, heq]
  · exact Or.inr htang
  · exfalso
    have hex : ∃ u ∈ Ioo 0 T, γ u = D.ptCells c := ⟨t, ht_Ioo, hpt⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = t := hpt_sub c ⟨hspec.1, hspec.2⟩ ⟨ht_Ioo, hpt⟩
    apply ht_notC
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_union_right _ ?_, ht_Ioo⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ c, ?_⟩
    rw [dif_pos hex, Finset.mem_singleton, heq]

/-- Lexicographic order on `Fin d → ℝ`. -/
def LexLE {d : ℕ} (w₁ w₂ : Fin d → ℝ) : Prop :=
  w₁ = w₂ ∨ ∃ j : Fin d, (∀ i : Fin d, i < j → w₁ i = w₂ i) ∧ w₁ j < w₂ j

lemma lexLE_refl {d : ℕ} (w : Fin d → ℝ) : LexLE w w := Or.inl rfl

lemma lexLE_antisymm {d : ℕ} {w₁ w₂ : Fin d → ℝ}
    (h12 : LexLE w₁ w₂) (h21 : LexLE w₂ w₁) : w₁ = w₂ := by
  rcases h12 with rfl | ⟨j₁, h₁eq, h₁lt⟩
  · rfl
  · rcases h21 with rfl | ⟨j₂, h₂eq, h₂lt⟩
    · rfl
    · exfalso
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · linarith [h₂eq j₁ hlt]
      · linarith
      · linarith [h₁eq j₂ hgt]

/-- Every nonempty compact subset of `Fin d → ℝ` has a lexicographic minimum. -/
lemma exists_lexMin_of_compact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ w ∈ K, ∀ w' ∈ K, LexLE w w' := by
  suffices h : ∀ k : ℕ, k ≤ d →
      ∃ m : Fin d → ℝ,
        ({v ∈ K | ∀ i : Fin d, i.1 < k → v i = m i}).Nonempty ∧
        ∀ v ∈ K,
          (∀ i : Fin d, i.1 < k → m i = v i) ∨
          ∃ j : Fin d, j.1 < k ∧ (∀ i : Fin d, i < j → m i = v i) ∧ m j < v j by
    obtain ⟨m, ⟨w, hwK, hwm⟩, hprop⟩ := h d le_rfl
    have hw_eq : w = m := funext fun i => hwm i i.2
    subst hw_eq
    refine ⟨w, hwK, fun w' hw' => ?_⟩
    rcases hprop w' hw' with heq | ⟨j, _, hpre, hlt⟩
    · exact Or.inl (funext fun i => heq i i.2)
    · exact Or.inr ⟨j, hpre, hlt⟩
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨w₀, hw₀⟩ := hK_ne
    exact ⟨w₀, ⟨w₀, hw₀, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
      fun _ _ => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero _))⟩
  | succ k ih =>
    intro hk
    obtain ⟨m, hKm_ne, hm_prop⟩ := ih (Nat.le_of_succ_le hk)
    let Kk : Set (Fin d → ℝ) := {v ∈ K | ∀ i : Fin d, i.1 < k → v i = m i}
    have hKk_closed : IsClosed {v : Fin d → ℝ | ∀ i : Fin d, i.1 < k → v i = m i} := by
      have heq : {v : Fin d → ℝ | ∀ i : Fin d, i.1 < k → v i = m i} =
          ⋂ i : Fin d, ⋂ (_ : i.1 < k), {v : Fin d → ℝ | v i = m i} := by
        ext v; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    have hKk_comp : IsCompact Kk := hK_comp.inter_right hKk_closed
    let jk : Fin d := ⟨k, hk⟩
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      hKk_comp.exists_isMinOn hKm_ne (continuous_apply jk).continuousOn
    refine ⟨w₀, ⟨w₀, hw₀_mem.1, fun i _ => rfl⟩, fun v hv => ?_⟩
    have hw₀_pre : ∀ i : Fin d, i.1 < k → w₀ i = m i := hw₀_mem.2
    rcases hm_prop v hv with heq | ⟨j, hj, hpre, hlt⟩
    · have hv_Kk : v ∈ Kk := ⟨hv, fun i hi => (heq i hi).symm⟩
      have hle : w₀ jk ≤ v jk := hw₀_min hv_Kk
      rcases eq_or_lt_of_le hle with hkeq | hklt
      · left
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
        · rw [hw₀_pre i hilt]; exact heq i hilt
        · have : i = jk := Fin.ext hieq
          rw [this]; exact hkeq
      · right
        exact ⟨jk, Nat.lt_succ_self k, fun i hi => by rw [hw₀_pre i hi]; exact heq i hi, hklt⟩
    · right
      exact ⟨j, Nat.lt_succ_of_lt hj,
        fun i hi => by rw [hw₀_pre i (lt_trans hi hj)]; exact hpre i hi,
        by rw [hw₀_pre j hj]; exact hlt⟩

/-- Topological embedding consequences of a continuous injection from a compact surface
into `ℝ^d`: preserves preconnectedness of complements and maps open neighbourhoods to
open neighbourhoods in `Set.range emb`. -/
lemma compact_inj_preconnected_compl {S : RealAnalyticSurface} {d : ℕ}
    {emb : S.carrier → (Fin d → ℝ)} (hinj : Function.Injective emb) (hcont : Continuous emb)
    (O : Set S.carrier) :
    IsPreconnected Oᶜ ↔ IsPreconnected (Set.range emb \ emb '' O) := by
  have himg_compl : Set.range emb \ emb '' O = emb '' Oᶜ := by
    ext w
    simp only [mem_diff, mem_range, mem_image, mem_compl_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, hnot⟩
      exact ⟨x, fun hx => hnot ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, fun ⟨y, hy, hyx⟩ => hx (hinj hyx ▸ hy)⟩
  rw [himg_compl]
  constructor
  · intro h
    exact h.image emb hcont.continuousOn
  · intro h U V hUo hVo hsub hU hV
    have hclosed : IsClosedMap emb := hcont.isClosedMap
    let U' : Set (Fin d → ℝ) := (emb '' Uᶜ)ᶜ
    let V' : Set (Fin d → ℝ) := (emb '' Vᶜ)ᶜ
    have hU'o : IsOpen U' := (hclosed Uᶜ hUo.isClosed_compl).isOpen_compl
    have hV'o : IsOpen V' := (hclosed Vᶜ hVo.isClosed_compl).isOpen_compl
    have hsub' : emb '' Oᶜ ⊆ U' ∪ V' := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hsub hx with hxU | hxV
      · left; rintro ⟨y, hy, hyx⟩; exact hy (hinj hyx ▸ hxU)
      · right; rintro ⟨y, hy, hyx⟩; exact hy (hinj hyx ▸ hxV)
    have hU' : (emb '' Oᶜ ∩ U').Nonempty := by
      rcases hU with ⟨x, hxO, hxU⟩
      exact ⟨emb x, ⟨x, hxO, rfl⟩, fun ⟨y, hy, hyx⟩ => hy (hinj hyx ▸ hxU)⟩
    have hV' : (emb '' Oᶜ ∩ V').Nonempty := by
      rcases hV with ⟨x, hxO, hxV⟩
      exact ⟨emb x, ⟨x, hxO, rfl⟩, fun ⟨y, hy, hyx⟩ => hy (hinj hyx ▸ hxV)⟩
    obtain ⟨_, ⟨x, hxO, rfl⟩, hxU', hxV'⟩ := h U' V' hU'o hV'o hsub' hU' hV'
    have hxU : x ∈ U := by
      by_contra hnot; exact hxU' ⟨x, hnot, rfl⟩
    have hxV : x ∈ V := by
      by_contra hnot; exact hxV' ⟨x, hnot, rfl⟩
    exact ⟨x, hxO, hxU, hxV⟩

lemma compact_inj_open_ball {S : RealAnalyticSurface} {d : ℕ}
    {emb : S.carrier → (Fin d → ℝ)} (hinj : Function.Injective emb) (hcont : Continuous emb)
    {U : Set S.carrier} (hUo : IsOpen U) {x : S.carrier} (hx : x ∈ U) :
    ∃ ε > 0, ∀ y : S.carrier, (∀ j : Fin d, |emb y j - emb x j| < ε) → y ∈ U := by
  have hcl : IsClosed (emb '' Uᶜ) := hcont.isClosedMap Uᶜ hUo.isClosed_compl
  have hnot : emb x ∉ emb '' Uᶜ := fun ⟨y, hy, hyx⟩ => hy (hinj hyx ▸ hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (emb x) hnot
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hdist : dist (emb y) (emb x) < ε := by
    rw [dist_pi_lt_iff hε]
    intro j; simpa [Real.dist_eq] using hy j
  by_contra hynot
  exact hball hdist ⟨y, hynot, rfl⟩

/-! ## 5. Uniform count `N₀` of isolated separating periodic orbits -/

/-- `LexLE` is `M`-definable on `ℝ^{d + d}`. -/
lemma OMinimalStructure.lexLE_mem (M : OMinimalStructure) (d : ℕ) :
    M.IsDefinable {z : Fin (d + d) → ℝ |
      LexLE (fun i => z (Fin.castAdd d i)) (fun i => z (Fin.natAdd d i))} := by
  have heq : {z : Fin (d + d) → ℝ |
        LexLE (fun i => z (Fin.castAdd d i)) (fun i => z (Fin.natAdd d i))} =
      (⋂ i ∈ (Finset.univ : Finset (Fin d)),
        {z : Fin (d + d) → ℝ | z (Fin.castAdd d i) = z (Fin.natAdd d i)}) ∪
      ⋃ j ∈ (Finset.univ : Finset (Fin d)),
        ((⋂ i ∈ (Finset.univ.filter (fun i : Fin d => i < j)),
          {z : Fin (d + d) → ℝ | z (Fin.castAdd d i) = z (Fin.natAdd d i)}) ∩
         {z : Fin (d + d) → ℝ | z (Fin.castAdd d j) < z (Fin.natAdd d j)}) := by
    ext z
    simp only [Set.mem_ofPred_eq, LexLE, mem_union, mem_iInter, Finset.mem_univ, forall_true_left,
      mem_iUnion, exists_true_left, mem_inter_iff, Finset.mem_filter, true_and]
    constructor
    · rintro (heq | ⟨j, hpre, hlt⟩)
      · exact Or.inl fun i => congrFun heq i
      · exact Or.inr ⟨j, hpre, hlt⟩
    · rintro (heq | ⟨j, hpre, hlt⟩)
      · exact Or.inl (funext heq)
      · exact Or.inr ⟨j, hpre, hlt⟩
  rw [heq]
  refine M.union_mem ?_ ?_
  · exact M.finset_biInter_mem Finset.univ _ fun i _ => M.eq_coord_mem (d + d) _ _
  · exact M.finset_biUnion_mem Finset.univ _ fun j _ =>
      M.inter_mem
        (M.finset_biInter_mem _ _ fun i _ => M.eq_coord_mem (d + d) _ _)
        (M.lt_mem (d + d) _ _)

/-- Uniform upper bound `N₀` on the number of isolated separating periodic orbits per
member of `F`, proved via `SphereTheoremB`, `OMinimalStandardProperties`, and
`AnalyticSurfaceOminSetup`. -/
theorem uniform_count_separating_limit_cycles
    {m : ℕ} (P : RealAnalyticManifold m)
    (S : RealAnalyticSurface)
    (F : AnalyticVectorFieldFamily P S)
    (Ran M : OMinimalStructure)
    (hThmB : SphereTheoremB Ran M)
    (hOMin : OMinimalStandardProperties M)
    (hSetup : AnalyticSurfaceOminSetup F Ran M) :
    ∃ N₀ : ℕ, ∀ p : P.carrier,
      {O : Set S.carrier |
        IsIsolatedPeriodicOrbit (F.eval p) O ∧ IsSeparatingPeriodicOrbit (F.eval p) O}.encard ≤
        (N₀ : ℕ∞) := by
  obtain ⟨embDim, kBox, Bcell, emb, paramDim, paramCoord, boxDom, boxSlope, boxToEmb,
    hemb_inj, hemb_cont, hemb_def, hbox_props, hcells⟩ := hSetup.box_atlas_and_cells
  -- For each box `b : Fin kBox`, `SolGraph b ⊆ ℝ^{paramDim + 4}` is `M`-definable by `SphereTheoremB`:
  let SolGraph : Fin kBox → Set (Fin (paramDim + 4) → ℝ) := fun b =>
    {w : Fin (paramDim + 4) → ℝ |
      ∃ (a : Fin paramDim → ℝ) (x₀ y₀ x y : ℝ) (I : Set ℝ) (Y : ℝ → ℝ),
        (∀ i : Fin paramDim, w (Fin.castAdd 4 i) = a i) ∧
        w (Fin.natAdd paramDim 0) = x₀ ∧
        w (Fin.natAdd paramDim 1) = y₀ ∧
        w (Fin.natAdd paramDim 2) = x ∧
        w (Fin.natAdd paramDim 3) = y ∧
        IsOpen I ∧ OrdConnected I ∧ x₀ ∈ I ∧ x ∈ I ∧
        Y x₀ = y₀ ∧ Y x = y ∧
        (∀ t ∈ I, Fin.append a ![t, Y t] ∈ boxDom b) ∧
        (∀ t ∈ I, HasDerivAt Y (boxSlope b (Fin.append a ![t, Y t])) t) ∧
        (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
          IsOpen I' → OrdConnected I' → x₀ ∈ I' → Y' x₀ = y₀ →
          (∀ t ∈ I', Fin.append a ![t, Y' t] ∈ boxDom b) →
          (∀ t ∈ I', HasDerivAt Y' (boxSlope b (Fin.append a ![t, Y' t])) t) →
          I' ⊆ I)}
  have hSol_def : ∀ b : Fin kBox, M.IsDefinable (SolGraph b) := fun b =>
    hThmB.2.2 paramDim (boxDom b) (boxSlope b) (hbox_props b).1 (hbox_props b).2.1
      (hbox_props b).2.2.1 (hbox_props b).2.2.2.1
  -- Graph of `boxToEmb b : Fin 2 → Fin embDim` in `ℝ^{2 + embDim}` is `M`-definable:
  let BoxEmbGraph : Fin kBox → Set (Fin (2 + embDim) → ℝ) := fun b =>
    {z : Fin (2 + embDim) → ℝ |
      ∀ j : Fin embDim, z (Fin.natAdd 2 j) = boxToEmb b ![z (Fin.castAdd embDim 0), z (Fin.castAdd embDim 1)] j}
  have hBoxEmb_def : ∀ b : Fin kBox, M.IsDefinable (BoxEmbGraph b) := by
    intro b
    let σj (j : Fin embDim) : Fin 3 → Fin (2 + embDim) :=
      fun r => if r = 0 then Fin.castAdd embDim 0 else if r = 1 then Fin.castAdd embDim 1 else Fin.natAdd 2 j
    have heq : BoxEmbGraph b =
        ⋂ j ∈ (Finset.univ : Finset (Fin embDim)),
          {z : Fin (2 + embDim) → ℝ | (fun r : Fin 3 => z (σj j r)) ∈
            {u : Fin 3 → ℝ | Fin.init u ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧
              u (Fin.last 2) = boxToEmb b (Fin.init u) j}} := by
      ext z
      simp only [BoxEmbGraph, Set.mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left,
        mem_univ, true_and]
      refine forall_congr' fun j => ?_
      have hinit : Fin.init (fun r : Fin 3 => z (σj j r)) =
          ![z (Fin.castAdd embDim 0), z (Fin.castAdd embDim 1)] := by
        ext r; fin_cases r <;> rfl
      rw [hinit]
      rfl
    rw [heq]
    exact M.finset_biInter_mem Finset.univ _ fun j _ =>
      M.preimage_reindex (σj j) ((hbox_props b).2.2.2.2 j)
  -- Helper: uniqueness of `y` in `SolGraph b` for fixed `(a, x₀, y₀, x)`!
  have hSol_unique : ∀ (b : Fin kBox) (a : Fin paramDim → ℝ) (x₀ y₀ x₁ y₁ x y : ℝ)
      (I : Set ℝ) (Y : ℝ → ℝ),
      IsOpen I → OrdConnected I → x₀ ∈ I → x₁ ∈ I → Y x₀ = y₀ → Y x₁ = y₁ →
      (∀ t ∈ I, Fin.append a ![t, Y t] ∈ boxDom b) →
      (∀ t ∈ I, HasDerivAt Y (boxSlope b (Fin.append a ![t, Y t])) t) →
      (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
        IsOpen I' → OrdConnected I' → x₀ ∈ I' → Y' x₀ = y₀ →
        (∀ t ∈ I', Fin.append a ![t, Y' t] ∈ boxDom b) →
        (∀ t ∈ I', HasDerivAt Y' (boxSlope b (Fin.append a ![t, Y' t])) t) → I' ⊆ I) →
      x ∈ Icc x₀ x₁ →
      (Fin.append a ![x₀, y₀, x, y] ∈ SolGraph b ↔ y = Y x) := by
    intro b a x₀ y₀ x₁ y₁ x y I Y hIo hIord hx₀I hx₁I hYx₀ hYx₁ hYdom hYd hYmax hxIcc
    have hxI : x ∈ I := hIord.out hx₀I hx₁I hxIcc
    constructor
    · rintro ⟨a', x₀', y₀', x', y', I', Y', ha', hx₀', hy₀', hx', hy', hI'o, hI'ord, hx₀'I', hx'I',
        hY'x₀, hY'x, hY'dom, hY'd, hY'max⟩
      have ha_eq : a = a' := funext fun i => by
        have := ha' i; simpa [Fin.append_left] using this
      have hx₀_eq : x₀ = x₀' := by simpa [Fin.append_right] using hx₀'
      have hy₀_eq : y₀ = y₀' := by simpa [Fin.append_right] using hy₀'
      have hx_eq : x = x' := by simpa [Fin.append_right] using hx'
      have hy_eq : y = y' := by simpa [Fin.append_right] using hy'
      rcases ha_eq with rfl; rcases hx₀_eq with rfl; rcases hy₀_eq with rfl
      rcases hx_eq with rfl; rcases hy_eq with rfl
      have hII' : I' ⊆ I := hYmax I' Y' hI'o hI'ord hx₀'I' hY'x₀ hY'dom hY'd
      have hYeq : Y' x = Y x := scalar_ode_unique_on_interval
        ((hbox_props b).2.2.1 a) ((hbox_props b).2.2.2.1 a)
        hI'o hI'ord hx₀'I' hY'dom hY'd
        (fun t ht => hYdom t (hII' ht)) (fun t ht => hYd t (hII' ht))
        (hY'x₀.trans hYx₀.symm) x hx'I'
      rw [← hY'x, hYeq]
    · rintro rfl
      exact ⟨a, x₀, y₀, x, Y x, I, Y,
        fun i => by simp [Fin.append, Fin.addCases],
        by simp [Fin.append, Fin.addCases],
        by simp [Fin.append, Fin.addCases],
        by simp [Fin.append, Fin.addCases],
        by simp [Fin.append, Fin.addCases],
        hIo, hIord, hx₀I, hxI, hYx₀, rfl, hYdom, hYd, hYmax⟩
  -- For each `L : ℕ` and `bs : Fin (L + 1) → Fin kBox`, construct the definable representative
  -- set `RepL L bs ⊆ ℝ^{paramDim + embDim}`!
  let cIdx : ∀ {L : ℕ}, Fin (L + 1) → Fin 4 → Fin (4 * (L + 1)) := fun {L} k r =>
    ⟨4 * k.1 + r.1, by omega⟩
  let Chain : ∀ (L : ℕ) (_bs : Fin (L + 1) → Fin kBox), Set (Fin (paramDim + 4 * (L + 1)) → ℝ) :=
    fun L bs =>
      {ac : Fin (paramDim + 4 * (L + 1)) → ℝ |
        let a := fun i : Fin paramDim => ac (Fin.castAdd (4 * (L + 1)) i)
        let c := fun j : Fin (4 * (L + 1)) => ac (Fin.natAdd paramDim j)
        ∀ k : Fin (L + 1),
          c (cIdx k 0) < c (cIdx k 2) ∧
          Fin.append a ![c (cIdx k 0), c (cIdx k 1), c (cIdx k 2), c (cIdx k 3)] ∈ SolGraph (bs k) ∧
          boxToEmb (bs k) ![c (cIdx k 2), c (cIdx k 3)] =
            boxToEmb (bs ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩)
              ![c (cIdx ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ 0),
                c (cIdx ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ 1)]}
  let ImgRel : ∀ (L : ℕ) (_bs : Fin (L + 1) → Fin kBox),
      Set (Fin ((paramDim + 4 * (L + 1)) + embDim) → ℝ) :=
    fun L bs =>
      {z |
        let ac := fun i : Fin (paramDim + 4 * (L + 1)) => z (Fin.castAdd embDim i)
        let a := fun i : Fin paramDim => ac (Fin.castAdd (4 * (L + 1)) i)
        let c := fun j : Fin (4 * (L + 1)) => ac (Fin.natAdd paramDim j)
        let w := fun j : Fin embDim => z (Fin.natAdd (paramDim + 4 * (L + 1)) j)
        ac ∈ Chain L bs ∧
        ∃ k : Fin (L + 1), ∃ x y : ℝ,
          c (cIdx k 0) ≤ x ∧ x ≤ c (cIdx k 2) ∧
          Fin.append a ![c (cIdx k 0), c (cIdx k 1), x, y] ∈ SolGraph (bs k) ∧
          w = boxToEmb (bs k) ![x, y]}
  have hChain_def : ∀ L bs, M.IsDefinable (Chain L bs) := by
    intro L bs
    let d := paramDim + 4 * (L + 1)
    let σSol (k : Fin (L + 1)) : Fin (paramDim + 4) → Fin d :=
      Fin.addCases (fun i => Fin.castAdd (4 * (L + 1)) i) (fun j => Fin.natAdd paramDim (cIdx k j))
    let σEmb1 (k : Fin (L + 1)) : Fin (2 + embDim) → Fin (d + embDim) :=
      Fin.addCases
        (fun i => Fin.castAdd embDim (Fin.natAdd paramDim (cIdx k (if i = 0 then 2 else 3))))
        (fun j => Fin.natAdd d j)
    let σEmb2 (k : Fin (L + 1)) : Fin (2 + embDim) → Fin (d + embDim) :=
      Fin.addCases
        (fun i => Fin.castAdd embDim (Fin.natAdd paramDim
          (cIdx ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ (if i = 0 then 0 else 1))))
        (fun j => Fin.natAdd d j)
    have heq : Chain L bs =
        ⋂ k ∈ (Finset.univ : Finset (Fin (L + 1))),
          ({ac : Fin d → ℝ | ac (Fin.natAdd paramDim (cIdx k 0)) < ac (Fin.natAdd paramDim (cIdx k 2))} ∩
           {ac : Fin d → ℝ | (fun r : Fin (paramDim + 4) => ac (σSol k r)) ∈ SolGraph (bs k)} ∩
           {ac : Fin d → ℝ | ∃ w : Fin embDim → ℝ,
             Fin.append ac w ∈
               ({z : Fin (d + embDim) → ℝ | (fun r => z (σEmb1 k r)) ∈ BoxEmbGraph (bs k)} ∩
                {z : Fin (d + embDim) → ℝ | (fun r => z (σEmb2 k r)) ∈
                    BoxEmbGraph (bs ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩)})}) := by
      ext ac
      simp only [Chain, Set.mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left,
        mem_inter_iff, BoxEmbGraph, and_assoc]
      refine forall_congr' fun k => ?_
      have hsol_rw : (fun r : Fin (paramDim + 4) => ac (σSol k r)) =
          Fin.append (fun i : Fin paramDim => ac (Fin.castAdd (4 * (L + 1)) i))
            ![ac (Fin.natAdd paramDim (cIdx k 0)), ac (Fin.natAdd paramDim (cIdx k 1)),
              ac (Fin.natAdd paramDim (cIdx k 2)), ac (Fin.natAdd paramDim (cIdx k 3))] := by
        ext r; refine Fin.addCases (fun i => by simp [σSol, Fin.append_left]) (fun j => ?_) r
        fin_cases j <;> simp [σSol, Fin.append_right]
      refine and_congr Iff.rfl (and_congr (by rw [← hsol_rw]; exact Iff.rfl) ?_)
      let k' : Fin (L + 1) := ⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
      constructor
      · intro heq_emb
        refine ⟨boxToEmb (bs k) ![ac (Fin.natAdd paramDim (cIdx k 2)), ac (Fin.natAdd paramDim (cIdx k 3))], ?_, ?_⟩
        · intro j; simp [σEmb1, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
        · intro j
          simp only [σEmb2, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
            ↓reduceIte, one_ne_zero]
          exact congrFun heq_emb j
      · rintro ⟨w, hw1, hw2⟩
        ext j
        have h1 := hw1 j; have h2 := hw2 j
        simp only [σEmb1, σEmb2, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
          ↓reduceIte, one_ne_zero] at h1 h2
        simpa [k'] using h1.symm.trans h2
    rw [heq]
    refine M.finset_biInter_mem Finset.univ _ fun k _ => M.inter_mem (M.inter_mem ?_ ?_) ?_
    · exact M.lt_mem d _ _
    · exact M.preimage_reindex (σSol k) (hSol_def (bs k))
    · exact M.proj_iter embDim (M.inter_mem (M.preimage_reindex (σEmb1 k) (hBoxEmb_def (bs k)))
        (M.preimage_reindex (σEmb2 k) (hBoxEmb_def _)))
  have hImgRel_def : ∀ L bs, M.IsDefinable (ImgRel L bs) := by
    intro L bs
    let d := paramDim + 4 * (L + 1)
    let σSol2 (k : Fin (L + 1)) : Fin (paramDim + 4) → Fin ((d + embDim) + 2) :=
      Fin.addCases
        (fun i => Fin.castAdd 2 (Fin.castAdd embDim (Fin.castAdd (4 * (L + 1)) i)))
        (fun j =>
          if j = 0 then Fin.castAdd 2 (Fin.castAdd embDim (Fin.natAdd paramDim (cIdx k 0)))
          else if j = 1 then Fin.castAdd 2 (Fin.castAdd embDim (Fin.natAdd paramDim (cIdx k 1)))
          else if j = 2 then Fin.natAdd (d + embDim) 0
          else Fin.natAdd (d + embDim) 1)
    let σEmb3 : Fin (2 + embDim) → Fin ((d + embDim) + 2) :=
      Fin.addCases (fun i => Fin.natAdd (d + embDim) i) (fun j => Fin.castAdd 2 (Fin.natAdd d j))
    have heq : ImgRel L bs =
        {z : Fin (d + embDim) → ℝ | (fun i => z (Fin.castAdd embDim i)) ∈ Chain L bs} ∩
        ⋃ k ∈ (Finset.univ : Finset (Fin (L + 1))),
          {z : Fin (d + embDim) → ℝ | ∃ xy : Fin 2 → ℝ,
            Fin.append z xy ∈
              ({u : Fin ((d + embDim) + 2) → ℝ |
                  u (Fin.castAdd 2 (Fin.castAdd embDim (Fin.natAdd paramDim (cIdx k 0)))) ≤ u (Fin.natAdd (d + embDim) 0)} ∩
               {u : Fin ((d + embDim) + 2) → ℝ |
                  u (Fin.natAdd (d + embDim) 0) ≤ u (Fin.castAdd 2 (Fin.castAdd embDim (Fin.natAdd paramDim (cIdx k 2))))} ∩
               {u : Fin ((d + embDim) + 2) → ℝ | (fun r => u (σSol2 k r)) ∈ SolGraph (bs k)} ∩
               {u : Fin ((d + embDim) + 2) → ℝ | (fun r => u (σEmb3 r)) ∈ BoxEmbGraph (bs k)})} := by
      ext z
      simp only [ImgRel, Set.mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_univ,
        exists_true_left, BoxEmbGraph]
      refine and_congr Iff.rfl (exists_congr fun k => ?_)
      constructor
      · rintro ⟨x, y, hx0, hx1, hsol, hw⟩
        refine ⟨![x, y], ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · simpa [Fin.append_left, Fin.append_right] using hx0
        · simpa [Fin.append_left, Fin.append_right] using hx1
        · convert hsol using 1
          ext r; refine Fin.addCases (fun i => by simp [σSol2, Fin.append_left]) (fun j => ?_) r
          fin_cases j <;> simp [σSol2, Fin.append_left, Fin.append_right]
        · intro j
          have hwj := congrFun hw j
          simpa [σEmb3, Fin.append_left, Fin.append_right] using hwj
      · rintro ⟨xy, ⟨⟨⟨hx0, hx1⟩, hsol⟩, hw⟩⟩
        refine ⟨xy 0, xy 1, ?_, ?_, ?_, ?_⟩
        · simpa [Fin.append_left, Fin.append_right] using hx0
        · simpa [Fin.append_left, Fin.append_right] using hx1
        · convert hsol using 1
          ext r; refine Fin.addCases (fun i => by simp [σSol2, Fin.append_left]) (fun j => ?_) r
          fin_cases j <;> simp [σSol2, Fin.append_left, Fin.append_right]
        · ext j; simpa [σEmb3, Fin.append_left, Fin.append_right] using hw j
    rw [heq]
    refine M.inter_mem (M.preimage_reindex _ (hChain_def L bs)) ?_
    refine M.finset_biUnion_mem Finset.univ _ fun k _ => M.proj_iter 2 ?_
    refine M.inter_mem (M.inter_mem (M.inter_mem ?_ ?_) ?_) ?_
    · exact M.le_coord_mem _ _ _
    · exact M.le_coord_mem _ _ _
    · exact M.preimage_reindex (σSol2 k) (hSol_def (bs k))
    · exact M.preimage_reindex σEmb3 (hBoxEmb_def (bs k))
  -- Separating chains `SepChain L bs ⊆ Chain L bs` are `M`-definable by `hOMin.definable_disconnected`:
  let CompRel : ∀ (L : ℕ) (_bs : Fin (L + 1) → Fin kBox),
      Set (Fin ((paramDim + 4 * (L + 1)) + embDim) → ℝ) :=
    fun L bs =>
      {z | (fun i => z (Fin.castAdd embDim i)) ∈ Chain L bs} ∩
      {z | (fun j => z (Fin.natAdd (paramDim + 4 * (L + 1)) j)) ∈ Set.range emb} ∩
      (ImgRel L bs)ᶜ
  have hCompRel_def : ∀ L bs, M.IsDefinable (CompRel L bs) := fun L bs =>
    M.inter_mem (M.inter_mem (M.preimage_reindex _ (hChain_def L bs))
      (M.preimage_reindex _ hemb_def)) (M.compl_mem (hImgRel_def L bs))
  let SepChain : ∀ (L : ℕ) (_bs : Fin (L + 1) → Fin kBox),
      Set (Fin (paramDim + 4 * (L + 1)) → ℝ) :=
    fun L bs =>
      Chain L bs ∩
      {ac | ¬ IsPreconnected {w : Fin embDim → ℝ | Fin.append ac w ∈ CompRel L bs}}
  have hSepChain_def : ∀ L bs, M.IsDefinable (SepChain L bs) := fun L bs =>
    M.inter_mem (hChain_def L bs) (hOMin.definable_disconnected (hCompRel_def L bs))
  -- Lex-min representative set `RepL L bs ⊆ ℝ^{paramDim + embDim}`:
  let RepL : ∀ (L : ℕ) (_bs : Fin (L + 1) → Fin kBox), Set (Fin (paramDim + embDim) → ℝ) :=
    fun L bs =>
      {aw |
        let a := fun i : Fin paramDim => aw (Fin.castAdd embDim i)
        let w := fun j : Fin embDim => aw (Fin.natAdd paramDim j)
        ∃ c : Fin (4 * (L + 1)) → ℝ,
          Fin.append a c ∈ SepChain L bs ∧
          Fin.append (Fin.append a c) w ∈ ImgRel L bs ∧
          ∀ w' : Fin embDim → ℝ,
            Fin.append (Fin.append a c) w' ∈ ImgRel L bs → LexLE w w'}
  have hRepL_def : ∀ L bs, M.IsDefinable (RepL L bs) := by
    intro L bs
    let d := paramDim + 4 * (L + 1)
    let σ1 : Fin d → Fin ((paramDim + embDim) + 4 * (L + 1)) :=
      Fin.addCases (fun i => Fin.castAdd _ (Fin.castAdd embDim i)) (fun j => Fin.natAdd (paramDim + embDim) j)
    let σ2 : Fin (d + embDim) → Fin ((paramDim + embDim) + 4 * (L + 1)) :=
      Fin.addCases σ1 (fun j => Fin.castAdd _ (Fin.natAdd paramDim j))
    let σ3 : Fin (d + embDim) → Fin (((paramDim + embDim) + 4 * (L + 1)) + embDim) :=
      Fin.addCases (fun i => Fin.castAdd embDim (σ1 i)) (fun j => Fin.natAdd _ j)
    let σ4 : Fin (embDim + embDim) → Fin (((paramDim + embDim) + 4 * (L + 1)) + embDim) :=
      Fin.addCases (fun j => Fin.castAdd embDim (Fin.castAdd _ (Fin.natAdd paramDim j))) (fun j => Fin.natAdd _ j)
    let Body : Set (Fin ((paramDim + embDim) + 4 * (L + 1)) → ℝ) :=
      {u | (fun r => u (σ1 r)) ∈ SepChain L bs} ∩
      {u | (fun r => u (σ2 r)) ∈ ImgRel L bs} ∩
      {u | ∀ w' : Fin embDim → ℝ,
        Fin.append u w' ∈
          {v : Fin (((paramDim + embDim) + 4 * (L + 1)) + embDim) → ℝ |
            (fun r => v (σ3 r)) ∈ ImgRel L bs →
            (fun r => v (σ4 r)) ∈
              {q : Fin (embDim + embDim) → ℝ |
                LexLE (fun i => q (Fin.castAdd embDim i)) (fun i => q (Fin.natAdd embDim i))}}}
    have hBody_def : M.IsDefinable Body :=
      M.inter_mem (M.inter_mem (M.preimage_reindex σ1 (hSepChain_def L bs))
        (M.preimage_reindex σ2 (hImgRel_def L bs)))
        (M.forall_iter embDim (M.imp_mem (M.preimage_reindex σ3 (hImgRel_def L bs))
          (M.preimage_reindex σ4 (M.lexLE_mem embDim))))
    have hproj := M.proj_iter (4 * (L + 1)) hBody_def
    convert hproj using 1
    ext aw
    simp only [RepL, Body, mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    refine exists_congr fun c => ?_
    have h1 : (fun r : Fin d => Fin.append aw c (σ1 r)) =
        Fin.append (fun i => aw (Fin.castAdd embDim i)) c := by
      ext r; refine Fin.addCases (fun i => by simp [σ1, Fin.append_left])
        (fun j => by simp [σ1, Fin.append_right]) r
    have h2 : (fun r : Fin (d + embDim) => Fin.append aw c (σ2 r)) =
        Fin.append (Fin.append (fun i => aw (Fin.castAdd embDim i)) c)
          (fun j => aw (Fin.natAdd paramDim j)) := by
      ext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp [σ2, σ1, Fin.addCases_left, Fin.append_left]
        · simp [σ2, σ1, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
      · simp only [σ2, Fin.addCases_right]
        rw [Fin.append_left, Fin.append_right]
    rw [h1, h2]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w' => ?_))
    have h3 : (fun r : Fin (d + embDim) => Fin.append (Fin.append aw c) w' (σ3 r)) =
        Fin.append (Fin.append (fun i => aw (Fin.castAdd embDim i)) c) w' := by
      ext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp [σ3, σ1, Fin.addCases_left, Fin.append_left]
        · simp [σ3, σ1, Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
      · simp only [σ3, Fin.addCases_right]
        rw [Fin.append_right, Fin.append_right]
    have h4a : (fun i : Fin embDim => Fin.append (Fin.append aw c) w' (σ4 (Fin.castAdd embDim i))) =
        (fun j => aw (Fin.natAdd paramDim j)) := by
      ext i; simp only [σ4, Fin.addCases_left]; rw [Fin.append_left, Fin.append_left]
    have h4b : (fun i : Fin embDim => Fin.append (Fin.append aw c) w' (σ4 (Fin.natAdd embDim i))) = w' := by
      ext i; simp only [σ4, Fin.addCases_right]; rw [Fin.append_right]
    rw [h3, h4a, h4b]
  -- Union over all `L ≤ 2 * Bcell` and all box sequences `bs : Fin (L + 1) → Fin kBox`:
  let Rep : Set (Fin (paramDim + embDim) → ℝ) :=
    ⋃ L ∈ Finset.range (2 * Bcell + 1),
      ⋃ bs ∈ (Finset.univ : Finset (Fin (L + 1) → Fin kBox)), RepL L bs
  have hRep_def : M.IsDefinable Rep :=
    M.finset_biUnion_mem _ _ fun L _ =>
      M.finset_biUnion_mem _ _ fun bs _ => hRepL_def L bs
  -- Isolated representatives `IsoRep ⊆ Rep`:
  let IsoRep : Set (Fin (paramDim + embDim) → ℝ) :=
    {aw ∈ Rep |
      ∃ ε : ℝ, 0 < ε ∧
        ∀ w' : Fin embDim → ℝ,
          Fin.append (fun i => aw (Fin.castAdd embDim i)) w' ∈ Rep →
          (∀ j : Fin embDim, |w' j - aw (Fin.natAdd paramDim j)| < ε) →
          w' = fun j => aw (Fin.natAdd paramDim j)}
  have hIsoRep_def : M.IsDefinable IsoRep := by
    let n := paramDim + embDim
    let σRep : Fin n → Fin ((n + 1) + embDim) :=
      Fin.addCases (fun i => Fin.castAdd embDim (Fin.castSucc (Fin.castAdd embDim i)))
        (fun j => Fin.natAdd (n + 1) j)
    let Cond : Set (Fin ((n + 1) + embDim) → ℝ) :=
      {v |
        (fun r => v (σRep r)) ∈ Rep →
        (∀ j : Fin embDim,
          |MvPolynomial.eval v (MvPolynomial.X (Fin.natAdd (n + 1) j) -
            MvPolynomial.X (Fin.castAdd embDim (Fin.castSucc (Fin.natAdd paramDim j))))| <
          MvPolynomial.eval v (MvPolynomial.X (Fin.castAdd embDim (Fin.last n)))) →
        ∀ j : Fin embDim,
          v (Fin.natAdd (n + 1) j) = v (Fin.castAdd embDim (Fin.castSucc (Fin.natAdd paramDim j)))}
    have hCond_def : M.IsDefinable Cond := by
      have heq : Cond =
          {v : Fin ((n + 1) + embDim) → ℝ | (fun r => v (σRep r)) ∈ Rep}ᶜ ∪
          (⋂ j ∈ (Finset.univ : Finset (Fin embDim)),
            {v : Fin ((n + 1) + embDim) → ℝ |
              |MvPolynomial.eval v (MvPolynomial.X (Fin.natAdd (n + 1) j) -
                MvPolynomial.X (Fin.castAdd embDim (Fin.castSucc (Fin.natAdd paramDim j))))| <
              MvPolynomial.eval v (MvPolynomial.X (Fin.castAdd embDim (Fin.last n)))})ᶜ ∪
          (⋂ j ∈ (Finset.univ : Finset (Fin embDim)),
            {v : Fin ((n + 1) + embDim) → ℝ |
              v (Fin.natAdd (n + 1) j) = v (Fin.castAdd embDim (Fin.castSucc (Fin.natAdd paramDim j)))}) := by
        ext v
        simp only [Cond, Set.mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, Finset.mem_univ,
          forall_true_left]
        tauto
      rw [heq]
      refine M.union_mem (M.union_mem (M.compl_mem (M.preimage_reindex σRep hRep_def))
        (M.compl_mem (M.finset_biInter_mem Finset.univ _ fun j _ => M.poly_abs_lt_mem _ _ _)))
        (M.finset_biInter_mem Finset.univ _ fun j _ => M.eq_coord_mem _ _ _)
    have hBody : M.IsDefinable
        ({u : Fin (n + 1) → ℝ | 0 < u (Fin.last n)} ∩
         {u : Fin (n + 1) → ℝ | ∀ w' : Fin embDim → ℝ, Fin.append u w' ∈ Cond}) :=
      M.inter_mem (M.const_lt_coord_mem (n + 1) 0 (Fin.last n)) (M.forall_iter embDim hCond_def)
    have hproj := M.inter_mem hRep_def (M.proj_mem hBody)
    convert hproj using 1
    ext aw
    simp only [IsoRep, Cond, mem_inter_iff, Set.mem_ofPred_eq, Fin.snoc_last, map_sub,
      MvPolynomial.eval_X]
    refine and_congr Iff.rfl (exists_congr fun ε =>
      and_congr (by change 0 < ε ↔ 0 < Fin.snoc (α := fun _ => ℝ) aw ε (Fin.last n); rw [Fin.snoc_last])
      (forall_congr' fun w' => ?_))
    have h1 : (fun r : Fin n => Fin.append (Fin.snoc aw ε) w' (σRep r)) =
        Fin.append (fun i => aw (Fin.castAdd embDim i)) w' := by
      ext r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simp [σRep, Fin.addCases_left, Fin.append_left, Fin.snoc_castSucc]
      · simp only [σRep, Fin.addCases_right]
        rw [Fin.append_right, Fin.append_right]
    rw [h1]
    simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : (Fin.snoc (α := fun _ => ℝ) aw ε (Fin.last n)) = ε := by
      simp [Fin.snoc]; intro h; omega
    rw [hlast]
    constructor
    · intro h hr hlt j; exact congrFun (h hr hlt) j
    · intro h hr hlt; exact funext (h hr hlt)
  -- Every fiber of `IsoRep` is discrete and definable, hence finite; by `uniform_finiteness`
  -- there is a uniform bound `N₀`!
  have hIso_fin : ∀ a : Fin paramDim → ℝ, {w : Fin embDim → ℝ | Fin.append a w ∈ IsoRep}.Finite := by
    intro a
    refine hOMin.definable_discrete_finite (M.fiber_mem hIsoRep_def a) ?_
    intro w hw
    obtain ⟨_, ε, hε, hiso⟩ := hw
    refine ⟨ε, hε, fun w' hw' hclose => ?_⟩
    have h1 : (fun i => Fin.append a w (Fin.castAdd embDim i)) = a := by
      ext i; simp [Fin.append, Fin.addCases]
    have h2 : (fun j => Fin.append a w (Fin.natAdd paramDim j)) = w := by
      ext j; simp [Fin.append, Fin.addCases]
    have hclose' : ∀ j : Fin embDim, |w' j - Fin.append a w (Fin.natAdd paramDim j)| < ε := by
      intro j; simpa [h2] using hclose j
    have hmem' : Fin.append (fun i => Fin.append a w (Fin.castAdd embDim i)) w' ∈ Rep := by
      rw [h1]; exact hw'.1
    simpa [h2] using hiso w' hmem' hclose'
  obtain ⟨N₀, hN₀⟩ := hOMin.uniform_finiteness hIsoRep_def hIso_fin
  refine ⟨N₀, fun p => ?_⟩
  -- For a fixed `p : P.carrier`:
  obtain ⟨D, hD_bound, hD_fwd, hD_bwd⟩ := hcells p
  -- Helper: any `ac ∈ SepChain L bs` with `a = paramCoord p` traces a genuine separating periodic orbit!
  have hSepChain_orbit : ∀ (L : ℕ) (bs : Fin (L + 1) → Fin kBox) (c : Fin (4 * (L + 1)) → ℝ),
      Fin.append (paramCoord p) c ∈ SepChain L bs →
      ∃ O : Set S.carrier, IsSeparatingPeriodicOrbit (F.eval p) O ∧
        emb '' O = {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ ImgRel L bs} := by
    intro L bs c hsep
    have hch := hsep.1
    have hdisc := hsep.2
    -- Extract maximal solutions `(I_k, Y_k)` for each piece `k : Fin (L + 1)`:
    have hpiece : ∀ k : Fin (L + 1),
        ∃ (I : Set ℝ) (Y : ℝ → ℝ),
          IsOpen I ∧ OrdConnected I ∧
          c (cIdx k 0) ∈ I ∧ c (cIdx k 2) ∈ I ∧
          Y (c (cIdx k 0)) = c (cIdx k 1) ∧ Y (c (cIdx k 2)) = c (cIdx k 3) ∧
          (∀ t ∈ I, Fin.append (paramCoord p) ![t, Y t] ∈ boxDom (bs k)) ∧
          (∀ t ∈ I, HasDerivAt Y (boxSlope (bs k) (Fin.append (paramCoord p) ![t, Y t])) t) ∧
          (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
            IsOpen I' → OrdConnected I' → c (cIdx k 0) ∈ I' → Y' (c (cIdx k 0)) = c (cIdx k 1) →
            (∀ t ∈ I', Fin.append (paramCoord p) ![t, Y' t] ∈ boxDom (bs k)) →
            (∀ t ∈ I', HasDerivAt Y' (boxSlope (bs k) (Fin.append (paramCoord p) ![t, Y' t])) t) →
            I' ⊆ I) := by
      intro k
      have hk := hch k
      simp only [Fin.append_left, Fin.append_right] at hk
      obtain ⟨a', x₀', y₀', x₁', y₁', I, Y, ha', hx₀', hy₀', hx₁', hy₁', hIo, hIord, hx₀I, hx₁I,
        hYx₀, hYx₁, hYdom, hYd, hYmax⟩ := hk.2.1
      have ha_eq : a' = paramCoord p := funext fun i => by simpa [Fin.append_left] using (ha' i).symm
      have hx₀_eq : x₀' = c (cIdx k 0) := by simpa [Fin.append_right] using hx₀'.symm
      have hy₀_eq : y₀' = c (cIdx k 1) := by simpa [Fin.append_right] using hy₀'.symm
      have hx₁_eq : x₁' = c (cIdx k 2) := by simpa [Fin.append_right] using hx₁'.symm
      have hy₁_eq : y₁' = c (cIdx k 3) := by simpa [Fin.append_right] using hy₁'.symm
      rcases ha_eq with rfl; rcases hx₀_eq with rfl; rcases hy₀_eq with rfl
      rcases hx₁_eq with rfl; rcases hy₁_eq with rfl
      exact ⟨I, Y, hIo, hIord, hx₀I, hx₁I, hYx₀, hYx₁, hYdom, hYd, hYmax⟩
    choose Is Ys hIs_open hIs_ord hIs_x₀ hIs_x₁ hYs_x₀ hYs_x₁ hYs_dom hYs_d hYs_max using hpiece
    obtain ⟨O, hO_per, hO_img⟩ := hD_bwd L bs
      (fun k => c (cIdx k 0)) (fun k => c (cIdx k 1)) (fun k => c (cIdx k 2)) (fun k => c (cIdx k 3)) Ys
      (fun k => by
        have hk := hch k
        simp only [Fin.append_left, Fin.append_right] at hk
        refine ⟨hk.1, hYs_x₀ k, hYs_x₁ k, fun x hx => ?_⟩
        have hxI : x ∈ Is k := (hIs_ord k).out (hIs_x₀ k) (hIs_x₁ k) hx
        exact ⟨hYs_dom k x hxI, hYs_d k x hxI⟩)
      (fun k => by
        have hk := hch k
        simpa [Fin.append_left, Fin.append_right] using hk.2.2)
    have himg_eq : emb '' O =
        {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ ImgRel L bs} := by
      rw [hO_img]
      ext w
      simp only [ImgRel, Set.mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc,
        Fin.append_left, Fin.append_right]
      constructor
      · rintro ⟨k, x, hxIcc, rfl⟩
        refine ⟨hch, k, x, Ys k x, hxIcc.1, hxIcc.2, ?_, rfl⟩
        exact (hSol_unique (bs k) (paramCoord p) (c (cIdx k 0)) (c (cIdx k 1))
          (c (cIdx k 2)) (c (cIdx k 3)) x (Ys k x) (Is k) (Ys k)
          (hIs_open k) (hIs_ord k) (hIs_x₀ k) (hIs_x₁ k) (hYs_x₀ k) (hYs_x₁ k)
          (hYs_dom k) (hYs_d k) (hYs_max k) hxIcc).mpr rfl
      · rintro ⟨_, k, x, y, hx0, hx1, hsol, hw⟩
        have hy_eq : y = Ys k x :=
          (hSol_unique (bs k) (paramCoord p) (c (cIdx k 0)) (c (cIdx k 1))
            (c (cIdx k 2)) (c (cIdx k 3)) x y (Is k) (Ys k)
            (hIs_open k) (hIs_ord k) (hIs_x₀ k) (hIs_x₁ k) (hYs_x₀ k) (hYs_x₁ k)
            (hYs_dom k) (hYs_d k) (hYs_max k) ⟨hx0, hx1⟩).mp hsol
        rcases hy_eq with rfl
        exact ⟨k, x, ⟨hx0, hx1⟩, hw.symm⟩
    have hcomp_eq : {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ CompRel L bs} =
        Set.range emb \ emb '' O := by
      rw [himg_eq]
      ext w
      simp only [CompRel, Set.mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_diff]
      have h1 : (fun i => Fin.append (Fin.append (paramCoord p) c) w (Fin.castAdd embDim i)) =
          Fin.append (paramCoord p) c := by ext i; simp [Fin.append, Fin.addCases]
      have h2 : (fun j => Fin.append (Fin.append (paramCoord p) c) w (Fin.natAdd _ j)) = w := by
        ext j; simp [Fin.append, Fin.addCases]
      rw [h1, h2]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hch, h.1⟩, h.2⟩⟩
    have hO_sep : IsSeparatingPeriodicOrbit (F.eval p) O := by
      refine ⟨hO_per, ?_⟩
      rw [compact_inj_preconnected_compl hemb_inj hemb_cont O, ← hcomp_eq]
      exact hdisc
    exact ⟨O, hO_sep, himg_eq⟩
  -- Every `w` with `Fin.append (paramCoord p) w ∈ Rep` is the lex-min of `emb '' O'` for some
  -- separating periodic orbit `O'` of `F.eval p`!
  have hRep_is_lexMin : ∀ w : Fin embDim → ℝ,
      Fin.append (paramCoord p) w ∈ Rep →
      ∃ O' : Set S.carrier, IsSeparatingPeriodicOrbit (F.eval p) O' ∧
        w ∈ emb '' O' ∧ ∀ w' ∈ emb '' O', LexLE w w' := by
    intro w hw
    simp only [Rep, RepL, mem_iUnion, Finset.mem_range, Finset.mem_univ, exists_true_left,
      Set.mem_ofPred_eq, Fin.append_left, Fin.append_right] at hw
    rcases hw with ⟨L, _, bs, c, hsep, hmem, hmin⟩
    obtain ⟨O', hO'_sep, hO'_img⟩ := hSepChain_orbit L bs c hsep
    refine ⟨O', hO'_sep, ?_, ?_⟩
    · rw [hO'_img]; exact hmem
    · intro w' hw'; rw [hO'_img] at hw'; exact hmin w' hw'
  -- Conversely, for EVERY isolated separating periodic orbit `O` of `F.eval p`, its unique lex-min
  -- representative `w_O ∈ emb '' O` lies in `{w | Fin.append (paramCoord p) w ∈ IsoRep}`!
  have hOrb_to_IsoRep : ∀ O : Set S.carrier,
      IsIsolatedPeriodicOrbit (F.eval p) O → IsSeparatingPeriodicOrbit (F.eval p) O →
      ∃ w : Fin embDim → ℝ,
        w ∈ emb '' O ∧ (∀ w' ∈ emb '' O, LexLE w w') ∧
        Fin.append (paramCoord p) w ∈ IsoRep := by
    intro O hIso hSep
    obtain ⟨γ, T, hT, hper, hIC, hrange, L, s, hL_le, hs0, hsLast, hs_mono, hs_pieces⟩ :=
      separating_orbit_bounded_pieces hSep (hSetup.consistent_side p O hSep) D hD_bound
    -- For each piece `k : Fin (L + 1)`, apply `hD_fwd`!
    have hpiece : ∀ k : Fin (L + 1),
        ∃ (b : Fin kBox) (x₀ y₀ x₁ y₁ : ℝ) (I : Set ℝ) (Y : ℝ → ℝ),
          x₀ < x₁ ∧ IsOpen I ∧ OrdConnected I ∧ Icc x₀ x₁ ⊆ I ∧
          Y x₀ = y₀ ∧ Y x₁ = y₁ ∧
          (∀ x ∈ I, Fin.append (paramCoord p) ![x, Y x] ∈ boxDom b) ∧
          (∀ x ∈ I, HasDerivAt Y (boxSlope b (Fin.append (paramCoord p) ![x, Y x])) x) ∧
          (∀ (I' : Set ℝ) (Y' : ℝ → ℝ),
            IsOpen I' → OrdConnected I' → x₀ ∈ I' → Y' x₀ = y₀ →
            (∀ x ∈ I', Fin.append (paramCoord p) ![x, Y' x] ∈ boxDom b) →
            (∀ x ∈ I', HasDerivAt Y' (boxSlope b (Fin.append (paramCoord p) ![x, Y' x])) x) →
            I' ⊆ I) ∧
          boxToEmb b ![x₀, y₀] = emb (γ (s k.castSucc)) ∧
          boxToEmb b ![x₁, y₁] = emb (γ (s k.succ)) ∧
          emb '' (γ '' Icc (s k.castSucc) (s k.succ)) = (fun x => boxToEmb b ![x, Y x]) '' Icc x₀ x₁ :=
      fun k => hD_fwd O γ T hT hper hIC hrange (s k.castSucc) (s k.succ)
        (hs_mono (Fin.castSucc_lt_succ (i := k))) (hs_pieces k)
    choose bs x₀s y₀s x₁s y₁s Is Ys hx_lt hIo hIord hIcc hYx₀ hYx₁ hYdom hYd hYmax hE0 hE1 hEimg
      using hpiece
    -- Pack `(x₀s, y₀s, x₁s, y₁s)` into `c : Fin (4 * (L + 1)) → ℝ`:
    let c : Fin (4 * (L + 1)) → ℝ := fun j =>
      let k : Fin (L + 1) := ⟨j.1 / 4, by omega⟩
      if j.1 % 4 = 0 then x₀s k
      else if j.1 % 4 = 1 then y₀s k
      else if j.1 % 4 = 2 then x₁s k
      else y₁s k
    have hc0 : ∀ k : Fin (L + 1), c (cIdx k 0) = x₀s k := fun k => by
      dsimp only [c, cIdx]; simp [Nat.mul_div_right _ (by decide : 0 < 4)]
    have hc1 : ∀ k : Fin (L + 1), c (cIdx k 1) = y₀s k := fun k => by
      dsimp only [c, cIdx]
      have hq : (4 * k.1 + 1) / 4 = k.1 := by omega
      have hr : (4 * k.1 + 1) % 4 = 1 := by omega
      simp [hq, hr]
    have hc2 : ∀ k : Fin (L + 1), c (cIdx k 2) = x₁s k := fun k => by
      dsimp only [c, cIdx]
      have hq : (4 * k.1 + 2) / 4 = k.1 := by omega
      have hr : (4 * k.1 + 2) % 4 = 2 := by omega
      simp [hq, hr]
    have hc3 : ∀ k : Fin (L + 1), c (cIdx k 3) = y₁s k := fun k => by
      dsimp only [c, cIdx]
      have hq : (4 * k.1 + 3) / 4 = k.1 := by omega
      have hr : (4 * k.1 + 3) % 4 = 3 := by omega
      simp [hq, hr]
    have hch : Fin.append (paramCoord p) c ∈ Chain L bs := by
      intro k
      simp only [Fin.append_left, Fin.append_right, hc0, hc1, hc2, hc3]
      refine ⟨hx_lt k, ?_, ?_⟩
      · exact (hSol_unique (bs k) (paramCoord p) (x₀s k) (y₀s k) (x₁s k) (y₁s k) (x₁s k) (y₁s k)
          (Is k) (Ys k) (hIo k) (hIord k) (hIcc k ⟨le_rfl, le_of_lt (hx_lt k)⟩)
          (hIcc k ⟨le_of_lt (hx_lt k), le_rfl⟩) (hYx₀ k) (hYx₁ k)
          (hYdom k) (hYd k) (hYmax k) ⟨le_of_lt (hx_lt k), le_rfl⟩).mpr (hYx₁ k).symm
      · rw [hE1 k, hE0]
        congr 1
        by_cases hlast : k.1 + 1 < L + 1
        · have hmod : (k.1 + 1) % (L + 1) = k.1 + 1 := Nat.mod_eq_of_lt hlast
          have hfin : (⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)).castSucc = k.succ :=
            Fin.ext (by simp [hmod])
          rw [hfin]
        · have hkL : k.1 = L := by omega
          have hmod : (k.1 + 1) % (L + 1) = 0 := by rw [hkL, Nat.mod_self]
          have hfin0 : (⟨(k.1 + 1) % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ : Fin (L + 1)).castSucc = 0 :=
            Fin.ext (by simp [hmod])
          have hfinL : k.succ = Fin.last (L + 1) := Fin.ext (by simp [hkL])
          rw [hfin0, hfinL, hs0, hsLast]
          simpa using hper 0
    -- Show `emb '' O = {w | Fin.append (Fin.append (paramCoord p) c) w ∈ ImgRel L bs}`!
    have himg_O : emb '' O =
        {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ ImgRel L bs} := by
      have hO_union : O = ⋃ k : Fin (L + 1), γ '' Icc (s k.castSucc) (s k.succ) := by
        ext x
        rw [← hrange]
        simp only [mem_range, mem_iUnion, mem_image, mem_Icc]
        constructor
        · rintro ⟨t, rfl⟩
          set t' := t - (⌊t / T⌋ : ℝ) * T
          have ht'0 : 0 ≤ t' := by
            have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
          have ht'T : t' ≤ T := le_of_lt (by
            have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith)
          have hγt' : γ t' = γ t := by
            have : t = t' + (⌊t / T⌋ : ℝ) * T := by dsimp only [t']; ring
            conv_rhs => rw [this]
            simpa [mul_comm] using (hper.int_mul ⌊t / T⌋ t').symm
          -- Find `k : Fin (L + 1)` with `s k.castSucc ≤ t' ≤ s k.succ`:
          have hexk : ∃ k : Fin (L + 1), s k.castSucc ≤ t' ∧ t' ≤ s k.succ := by
            let S_le : Finset (Fin (L + 2)) := Finset.univ.filter (fun i => s i ≤ t')
            have h0_mem : (0 : Fin (L + 2)) ∈ S_le := by
              simp [S_le, hs0, ht'0]
            let imax := S_le.max' ⟨0, h0_mem⟩
            have himax_le : s imax ≤ t' := (Finset.mem_filter.mp (Finset.max'_mem S_le _)).2
            by_cases hlast : imax = Fin.last (L + 1)
            · refine ⟨⟨L, Nat.lt_succ_self L⟩, ?_, ?_⟩
              · have h1 : t' = T := le_antisymm ht'T (by rw [← hsLast, ← hlast]; exact himax_le)
                rw [h1, ← hsLast]; exact hs_mono.monotone (Fin.le_last _)
              · have hsucc : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)).succ = Fin.last (L + 1) := Fin.ext rfl
                rw [hsucc, hsLast]; exact ht'T
            · have himax_lt : imax.1 < L + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ imax.2)
                (fun h => hlast (Fin.ext h))
              refine ⟨⟨imax.1, himax_lt⟩, himax_le, ?_⟩
              by_contra hgt
              push Not at hgt
              have hmem_succ : (⟨imax.1, himax_lt⟩ : Fin (L + 1)).succ ∈ S_le := by
                simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and]
                exact le_of_lt hgt
              have hle_max := Finset.le_max' S_le _ hmem_succ
              exact absurd hle_max (not_le.mpr (Nat.lt_succ_self imax.1))
          obtain ⟨k, hk1, hk2⟩ := hexk
          exact ⟨k, t', ⟨hk1, hk2⟩, hγt'⟩
        · rintro ⟨k, t, _, rfl⟩; exact ⟨t, rfl⟩
      rw [hO_union, Set.image_iUnion]
      simp_rw [hEimg]
      ext w
      simp only [ImgRel, Set.mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc,
        Fin.append_left, Fin.append_right, hc0, hc1, hc2, hc3]
      constructor
      · rintro ⟨k, x, hxIcc, rfl⟩
        refine ⟨hch, k, x, Ys k x, hxIcc.1, hxIcc.2, ?_, rfl⟩
        exact (hSol_unique (bs k) (paramCoord p) (x₀s k) (y₀s k) (x₁s k) (y₁s k) x (Ys k x)
          (Is k) (Ys k) (hIo k) (hIord k) (hIcc k ⟨le_rfl, le_of_lt (hx_lt k)⟩)
          (hIcc k ⟨le_of_lt (hx_lt k), le_rfl⟩) (hYx₀ k) (hYx₁ k)
          (hYdom k) (hYd k) (hYmax k) hxIcc).mpr rfl
      · rintro ⟨_, k, x, y, hx0, hx1, hsol, hw⟩
        have hy_eq : y = Ys k x :=
          (hSol_unique (bs k) (paramCoord p) (x₀s k) (y₀s k) (x₁s k) (y₁s k) x y
            (Is k) (Ys k) (hIo k) (hIord k) (hIcc k ⟨le_rfl, le_of_lt (hx_lt k)⟩)
            (hIcc k ⟨le_of_lt (hx_lt k), le_rfl⟩) (hYx₀ k) (hYx₁ k)
            (hYdom k) (hYd k) (hYmax k) ⟨hx0, hx1⟩).mp hsol
        rcases hy_eq with rfl
        exact ⟨k, x, ⟨hx0, hx1⟩, hw.symm⟩
    have hsep_c : Fin.append (paramCoord p) c ∈ SepChain L bs := by
      refine ⟨hch, ?_⟩
      have hcomp_eq : {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ CompRel L bs} =
          Set.range emb \ emb '' O := by
        rw [himg_O]
        ext w
        simp only [CompRel, Set.mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_diff,
          Fin.append_left, Fin.append_right]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hch, h.1⟩, h.2⟩⟩
      change ¬ IsPreconnected {w : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w ∈ CompRel L bs}
      rw [hcomp_eq, ← compact_inj_preconnected_compl hemb_inj hemb_cont O]
      exact hSep.2
    -- Since `O = γ '' Icc 0 T` is nonempty and compact, `emb '' O` is nonempty and compact,
    -- hence has a lexicographic minimum `w_O ∈ emb '' O`!
    have hO_comp : IsCompact O := by
      have heq : O = γ '' Icc 0 T := by
        ext x; rw [← hrange]; constructor
        · rintro ⟨t, rfl⟩
          set t' := t - (⌊t / T⌋ : ℝ) * T
          refine ⟨t', ⟨?_, ?_⟩, ?_⟩
          · have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
          · exact le_of_lt (by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith)
          · have : t = t' + (⌊t / T⌋ : ℝ) * T := by dsimp only [t']; ring
            conv_rhs => rw [this]
            simpa [mul_comm] using (hper.int_mul ⌊t / T⌋ t').symm
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      rw [heq]; exact isCompact_Icc.image hIC.1
    obtain ⟨w, hw_mem, hw_min⟩ := exists_lexMin_of_compact (hO_comp.image hemb_cont)
      ⟨emb (γ 0), ⟨γ 0, hrange ▸ mem_range_self 0, rfl⟩⟩
    have hw_Rep : Fin.append (paramCoord p) w ∈ Rep := by
      simp only [Rep, RepL, mem_iUnion, Finset.mem_range, Finset.mem_univ, exists_true_left,
        Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
      refine ⟨L, Nat.lt_succ_of_le hL_le, bs, c, hsep_c, ?_, ?_⟩
      · change w ∈ {w' : Fin embDim → ℝ | Fin.append (Fin.append (paramCoord p) c) w' ∈ ImgRel L bs}
        rw [← himg_O]; exact hw_mem
      · intro w' hw'
        have hw'_in : w' ∈ emb '' O := by rw [himg_O]; exact hw'
        exact hw_min w' hw'_in
    -- Show `w` is ISOLATED in `{w' | Fin.append (paramCoord p) w' ∈ Rep}` using `flow_box_and_ift`
    -- and `separating_orbit_single_crossing`!
    rcases hw_mem with ⟨x, hxO, rfl⟩
    obtain ⟨a, b, τ, i, U, hab, hτ_cont, hUo, hxU, hτ_dom, hτ_diff, hτ_trans, hflow_iso⟩ :=
      hSetup.flow_box_and_ift.1 p O hIso x hxO
    obtain ⟨ε, hε, hball_U⟩ := compact_inj_open_ball hemb_inj hemb_cont hUo hxU
    refine ⟨emb x, ⟨x, hxO, rfl⟩, hw_min, hw_Rep, ε, hε, fun w' hw'_Rep hclose => ?_⟩
    simp only [Fin.append_left, Fin.append_right] at hw'_Rep hclose ⊢
    obtain ⟨O', hO'_sep, ⟨y, hyO', hy_eq⟩, hw'_min⟩ := hRep_is_lexMin w' hw'_Rep
    have hyU : y ∈ U := hball_U y (fun j => by simpa [hy_eq] using hclose j)
    have hsub_cross : (O' ∩ τ '' Ioo a b).Subsingleton := by
      intro z₁ hz₁ z₂ hz₂
      rcases hz₁.2 with ⟨s₁, hs₁, rfl⟩
      rcases hz₂.2 with ⟨s₂, hs₂, rfl⟩
      have hsc := separating_orbit_single_crossing (hSetup.consistent_side p O' hO'_sep)
        hτ_cont hτ_dom hτ_diff hτ_trans
      rw [hsc ⟨hs₁, hz₁.1⟩ ⟨hs₂, hz₂.1⟩]
    have hO'_eq : O' = O := hflow_iso O' hO'_sep.1 ⟨y, hyO', hyU⟩ hsub_cross
    subst hO'_eq
    exact lexLE_antisymm (hw'_min (emb x) ⟨x, hxO, rfl⟩) (hw_min w' (hy_eq ▸ ⟨y, hyO', rfl⟩))
  -- Finally, map `{O | IsIsolated ∧ IsSeparating}` injectively into `{w | Fin.append (paramCoord p) w ∈ IsoRep}`!
  let IsoSep : Set (Set S.carrier) :=
    {O | IsIsolatedPeriodicOrbit (F.eval p) O ∧ IsSeparatingPeriodicOrbit (F.eval p) O}
  let φ : IsoSep → {w : Fin embDim → ℝ | Fin.append (paramCoord p) w ∈ IsoRep} :=
    fun ⟨O, hO⟩ =>
      let hw := hOrb_to_IsoRep O hO.1 hO.2
      ⟨Classical.choose hw, (Classical.choose_spec hw).2.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨O₁, hO₁⟩ ⟨O₂, hO₂⟩ heq
    have hspec₁ := Classical.choose_spec (hOrb_to_IsoRep O₁ hO₁.1 hO₁.2)
    have hspec₂ := Classical.choose_spec (hOrb_to_IsoRep O₂ hO₂.1 hO₂.2)
    have hw_eq : Classical.choose (hOrb_to_IsoRep O₁ hO₁.1 hO₁.2) =
        Classical.choose (hOrb_to_IsoRep O₂ hO₂.1 hO₂.2) := congrArg Subtype.val heq
    rcases hspec₁.1 with ⟨x₁, hx₁, hx₁_eq⟩
    rcases hspec₂.1 with ⟨x₂, hx₂, hx₂_eq⟩
    have hx_eq : x₁ = x₂ := hemb_inj (hx₁_eq.trans (hw_eq.trans hx₂_eq.symm))
    subst hx_eq
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (periodicOrbit_disjoint_of_ne hO₁.1.1 hO₂.1.1 hne) hx₁ hx₂
  calc IsoSep.encard
      ≤ {w : Fin embDim → ℝ | Fin.append (paramCoord p) w ∈ IsoRep}.encard := by
        rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
        exact ENat.card_le_card_of_injective hφ_inj
    _ ≤ (N₀ : ℕ∞) := hN₀ (paramCoord p)

/-! ## 6. Isolation of return zeros, definable log-derivative limits, and uniform order bound -/

/-- If `O` is an isolated periodic orbit with a regular analytic transverse first-return
map `r`, then `0` is an isolated fixed point of `r` (`r s ≠ s` for `0 < |s| < η`). -/
theorem isolated_return_zero_isolated {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {O : Set S.carrier} (hIso : IsIsolatedPeriodicOrbit X O)
    {r : ℝ → ℝ} {δ : ℝ} (hRet : HasTransverseFirstReturn X O r δ) :
    ∃ η > 0, ∀ s : ℝ, 0 < |s| → |s| < η → r s ≠ s := by
  obtain ⟨_, W, hW_open, hO_sub_W, hW_iso⟩ := hIso
  obtain ⟨hδ, δ', hδ', hδ'_le, _, _, _, i, σ, τ, γ, hσ_tgt, hσ_an, _, hdet,
    hτ_cont, hτ_pos, _, hγ_prop, hγ0_per, hγ0_range⟩ := hRet
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨neg_lt_zero.mpr hδ', hδ'⟩
  have hγ0_IC : IsIntegralCurve X (γ 0) := (hγ_prop 0 h0_mem).1
  have hγ0_W : ∀ t ∈ Icc (0 : ℝ) (τ 0 + 1), γ 0 t ∈ W := fun t _ =>
    hO_sub_W (hγ0_range ▸ mem_range_self t)
  obtain ⟨U₀, hU₀_open, hγ0_U₀, hstay⟩ :=
    integralCurve_stay_in_open_nhds hγ0_IC (by linarith [hτ_pos 0 h0_mem]) hW_open hγ0_W
  -- Continuity of `s ↦ S.invFun i (σ s)` at `0`:
  have hσ_cont0 : ContinuousAt σ 0 :=
    (hσ_an 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).continuousAt
  have hinv_cont0 : ContinuousAt (fun s => S.invFun i (σ s)) 0 :=
    ((S.invFun_cont i).continuousAt ((S.target_open i).mem_nhds (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ, hδ⟩))).comp hσ_cont0
  have hU₀_nhds : {s | S.invFun i (σ s) ∈ U₀} ∈ 𝓝 (0 : ℝ) := by
    have h0U : S.invFun i (σ 0) ∈ U₀ := by rw [← (hγ_prop 0 h0_mem).2.1]; exact hγ0_U₀
    exact hinv_cont0.preimage_mem_nhds (hU₀_open.mem_nhds h0U)
  have hτ_nhds : {s | τ s ≤ τ 0 + 1} ∈ 𝓝 (0 : ℝ) := by
    have hτc : ContinuousAt τ 0 := hτ_cont.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
    filter_upwards [hτc.eventually (gt_mem_nhds (lt_add_one (τ 0)))] with s hs using le_of_lt hs
  -- Nonvanishing of `X.localVec i (σ s)` near `0`:
  have hX0_ne : X.localVec i (σ 0) ≠ 0 := by
    intro h0; apply hdet; simp [det2, h0]
  have hX_nhds : {s | X.localVec i (σ s) ≠ 0} ∈ 𝓝 (0 : ℝ) := by
    have hXc : ContinuousAt (fun s => X.localVec i (σ s)) 0 :=
      (X.analytic i (σ 0) (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ, hδ⟩)).continuousAt.comp hσ_cont0
    exact hXc.eventually_ne hX0_ne
  -- Local injectivity of `σ` at `0`: since `deriv σ 0 ≠ 0`, `σ s ≠ σ 0` for `0 < |s|` small!
  have hdσ0_ne : deriv σ 0 ≠ 0 := by
    intro h0; apply hdet; simp [det2, h0]
  have hσ_ne0 : ∃ η₁ > 0, ∀ s : ℝ, 0 < |s| → |s| < η₁ → σ s ≠ σ 0 := by
    have hd : HasDerivAt σ (deriv σ 0) 0 :=
      (hσ_an 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).differentiableAt.hasDerivAt
    have hlim : Tendsto (fun s : ℝ => s⁻¹ • (σ s - σ 0)) (𝓝[≠] 0) (𝓝 (deriv σ 0)) :=
      hasDerivAt_iff_tendsto_slope.mp hd |>.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s _ using by simp [slope_def_module])
    have hne_ev := hlim.eventually_ne hdσ0_ne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
    obtain ⟨η₁, hη₁, hprop⟩ := hne_ev
    refine ⟨η₁, hη₁, fun s hs0 hs1 hseq => ?_⟩
    have hs_ne : s ≠ 0 := abs_pos.mp hs0
    have hball : dist s 0 < η₁ := by simpa [Real.dist_eq] using hs1
    have hne := hprop hball hs_ne
    rw [hseq, sub_self, smul_zero] at hne
    exact hne rfl
  obtain ⟨η₁, hη₁, hσ_inj0⟩ := hσ_ne0
  obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU₀_nhds (Filter.inter_mem hτ_nhds hX_nhds))
  refine ⟨min δ' (min η₁ η₂), lt_min hδ' (lt_min hη₁ hη₂), fun s hs0 hs_lt hfix => ?_⟩
  have hs_δ' : s ∈ Ioo (-δ') δ' := abs_lt.mp (lt_of_lt_of_le hs_lt (min_le_left _ _))
  have hs_η₁ : |s| < η₁ := lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hs_η₂ : s ∈ Metric.ball (0 : ℝ) η₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have ⟨hγs_U₀, hτs_le, hXs_ne⟩ := hη₂_sub hs_η₂
  have ⟨hγs_IC, hγs0, hγs_ret, _⟩ := hγ_prop s hs_δ'
  have hτs_pos : 0 < τ s := hτ_pos s hs_δ'
  -- `γ s` is `τ s`-periodic:
  have hγs_per : Function.Periodic (γ s) (τ s) := by
    intro t
    have h := sec3_integralCurve_unique (sec3_isIntegralCurve_shift hγs_IC (τ s)) hγs_IC (t₀ := 0)
      (by simp only [zero_add]; rw [hγs_ret, hfix, hγs0])
    exact h t
  -- `γ s` is nonconstant (since `X.localVec i (σ s) ≠ 0`):
  have hγs_nonconst : ∃ t₁ t₂, γ s t₁ ≠ γ s t₂ := by
    by_contra hall
    push Not at hall
    have hconst : ∀ t, γ s t = γ s 0 := fun t => hall t 0
    have hdom0 : γ s 0 ∈ S.dom i := by
      rw [hγs0]; exact S.mapsTo_invFun i (hσ_tgt s ⟨by linarith [hs_δ'.1], by linarith [hs_δ'.2]⟩)
    have hd1 := hγs_IC.2 0 i hdom0
    have hfun : (fun u => S.toFun i (γ s u)) = fun _ => S.toFun i (γ s 0) :=
      funext fun u => by rw [hconst u]
    rw [hfun] at hd1
    have hzero : X.localVec i (S.toFun i (γ s 0)) = 0 :=
      hd1.unique (hasDerivAt_const 0 _)
    rw [hγs0, S.right_inv i (hσ_tgt s ⟨by linarith [hs_δ'.1], by linarith [hs_δ'.2]⟩)] at hzero
    exact hXs_ne hzero
  have hO'_per : IsPeriodicOrbit X (Set.range (γ s)) :=
    ⟨γ s, τ s, hτs_pos, hγs_per, hγs_nonconst, hγs_IC, rfl⟩
  -- `Set.range (γ s) ⊆ W`:
  have hO'_sub_W : Set.range (γ s) ⊆ W := by
    rintro _ ⟨t, rfl⟩
    set t' := t - (⌊t / τ s⌋ : ℝ) * τ s
    have ht'0 : 0 ≤ t' := by
      have := (le_div_iff₀ hτs_pos).mp (Int.floor_le (t / τ s)); linarith
    have ht'le : t' ≤ τ 0 + 1 := by
      have h1 : t < ((⌊t / τ s⌋ : ℝ) + 1) * τ s := (div_lt_iff₀ hτs_pos).mp (Int.lt_floor_add_one (t / τ s))
      have h2 : t' < τ s := by dsimp only [t']; nlinarith
      change τ s ≤ τ 0 + 1 at hτs_le
      linarith [hτs_le]
    have hγt' : γ s t' = γ s t := by
      have : t = t' + (⌊t / τ s⌋ : ℝ) * τ s := by dsimp only [t']; ring
      conv_rhs => rw [this]
      simpa [mul_comm] using (hγs_per.int_mul ⌊t / τ s⌋ t').symm
    rw [← hγt']
    exact hstay (γ s) hγs_IC (by rw [hγs0]; exact hγs_U₀) t' ⟨ht'0, ht'le⟩
  have hO'_eq : Set.range (γ s) = O := hW_iso _ hO'_per hO'_sub_W
  -- Hence `S.invFun i (σ s) = γ s 0 ∈ O = Set.range (γ 0)`:
  have hmemO : S.invFun i (σ s) ∈ Set.range (γ 0) := by
    rw [hγ0_range, ← hO'_eq, ← hγs0]; exact mem_range_self 0
  rcases hmemO with ⟨t, ht⟩
  have hτ0_pos : 0 < τ 0 := hτ_pos 0 h0_mem
  set t' := t - (⌊t / τ 0⌋ : ℝ) * τ 0
  have ht'0 : 0 ≤ t' := by
    have := (le_div_iff₀ hτ0_pos).mp (Int.floor_le (t / τ 0)); linarith
  have ht'lt : t' < τ 0 := by
    have := (div_lt_iff₀ hτ0_pos).mp (Int.lt_floor_add_one (t / τ 0)); linarith
  have hγ0t' : γ 0 t' = S.invFun i (σ s) := by
    have : t = t' + (⌊t / τ 0⌋ : ℝ) * τ 0 := by dsimp only [t']; ring
    rw [← ht, this]; simpa [mul_comm] using (hγ0_per.int_mul ⌊t / τ 0⌋ t').symm
  have ht'_eq0 : t' = 0 := by
    by_contra hne
    have ht'_pos : 0 < t' := lt_of_le_of_ne ht'0 (Ne.symm hne)
    have hnot := (hγ_prop 0 h0_mem).2.2.2 t' ⟨ht'_pos, ht'lt⟩
    exact hnot (hγ0t'.symm ▸ ⟨σ s, ⟨s, ⟨by linarith [hs_δ'.1], by linarith [hs_δ'.2]⟩, rfl⟩, rfl⟩)
  rw [ht'_eq0, (hγ_prop 0 h0_mem).2.1] at hγ0t'
  have hσ_eq : σ 0 = σ s := by
    have := congrArg (S.toFun i) hγ0t'
    rwa [S.right_inv i (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ, hδ⟩),
      S.right_inv i (hσ_tgt s ⟨by linarith [hs_δ'.1], by linarith [hs_δ'.2]⟩)] at this
  exact hσ_inj0 s hs0 hs_η₁ hσ_eq.symm

/-- **Section 3 (Main Theorem):** Uniform multiplicity bound for separating limit cycles
on any closed connected orientable real analytic surface. -/
theorem theorem_sec3_separating_multiplicity_bound_proof
    {m : ℕ} (P : RealAnalyticManifold m)
    (S : RealAnalyticSurface)
    (F : AnalyticVectorFieldFamily P S)
    (Ran M : OMinimalStructure)
    (hThmB : SphereTheoremB Ran M)
    (hOMin : OMinimalStandardProperties M)
    (hSetup : AnalyticSurfaceOminSetup F Ran M) :
    ∃ C : ℕ, ∀ p : P.carrier,
      ∀ s : Finset (Set S.carrier),
        (∀ O ∈ s, IsIsolatedPeriodicOrbit (F.eval p) O ∧
                  IsSeparatingPeriodicOrbit (F.eval p) O) →
        (∑ O ∈ s, orbitMultiplicity (F.eval p) O) ≤ (C : ℕ∞) := by
  -- 1. Uniform count bound `N₀`:
  obtain ⟨N₀, hN₀⟩ := uniform_count_separating_limit_cycles P S F Ran M hThmB hOMin hSetup
  -- 2. Uniform order bound `K₀` via the definable return-map family, logarithmic-derivative
  --    limit `tendsto_logDeriv_mul_eq_analyticOrderNatAt`, and 1D o-minimality:
  obtain ⟨qRet, Θ, R, hΘ_def, hR_def, hR_an, hR_cover⟩ := hSetup.flow_box_and_ift.2
  let RGraph : Set (Fin (qRet + 2) → ℝ) :=
    {z | (fun i => z (Fin.castAdd 2 i)) ∈ Θ ∧
      R (fun i => z (Fin.castAdd 2 i)) (z (Fin.natAdd qRet 0)) = z (Fin.natAdd qRet 1)}
  -- `Θ_iso = {θ ∈ Θ | ∃ δ > 0, ∀ s, 0 < |s| ∧ |s| < δ → R θ s ≠ s}` is `M`-definable:
  let Θ_iso : Set (Fin qRet → ℝ) :=
    {θ ∈ Θ | ∃ δ > 0, ∀ s : ℝ, 0 < |s| → |s| < δ → R θ s ≠ s}
  have hΘ_iso_def : M.IsDefinable Θ_iso := by
    let σR : Fin (qRet + 2) → Fin ((qRet + 1) + 1) :=
      Fin.addCases (fun i => Fin.castSucc (Fin.castSucc i)) (fun _ => Fin.last (qRet + 1))
    let Check : Set (Fin ((qRet + 1) + 1) → ℝ) :=
      {v |
        0 < |MvPolynomial.eval v (MvPolynomial.X (Fin.last (qRet + 1)))| →
        |MvPolynomial.eval v (MvPolynomial.X (Fin.last (qRet + 1)))| <
          MvPolynomial.eval v (MvPolynomial.X (Fin.castSucc (Fin.last qRet))) →
        (fun r => v (σR r)) ∉ RGraph}
    have hCheck_def : M.IsDefinable Check := by
      have heq : Check =
          ({v : Fin ((qRet + 1) + 1) → ℝ | MvPolynomial.eval v (MvPolynomial.X (Fin.last (qRet + 1))) = 0}ᶜ)ᶜ ∪
          ({v : Fin ((qRet + 1) + 1) → ℝ |
            |MvPolynomial.eval v (MvPolynomial.X (Fin.last (qRet + 1)))| <
              MvPolynomial.eval v (MvPolynomial.X (Fin.castSucc (Fin.last qRet)))})ᶜ ∪
          ({v : Fin ((qRet + 1) + 1) → ℝ | (fun r => v (σR r)) ∈ RGraph})ᶜ := by
        ext v
        simp only [Check, Set.mem_ofPred_eq, mem_union, mem_compl_iff, MvPolynomial.eval_X, abs_pos]
        tauto
      rw [heq]
      refine M.union_mem (M.union_mem (M.compl_mem (M.compl_mem (M.poly_zero_mem _ _)))
        (M.compl_mem (M.poly_abs_lt_mem _ _ _)))
        (M.compl_mem (M.preimage_reindex σR hR_def))
    have hBody : M.IsDefinable
        ({u : Fin (qRet + 1) → ℝ | 0 < u (Fin.last qRet)} ∩
         {u : Fin (qRet + 1) → ℝ | ∀ s : ℝ, Fin.snoc u s ∈ Check}) :=
      M.inter_mem (M.const_lt_coord_mem (qRet + 1) 0 (Fin.last qRet)) (M.forall_mem hCheck_def)
    have hfull := M.inter_mem hΘ_def (M.proj_mem hBody)
    convert hfull using 1
    ext θ
    simp only [Θ_iso, Check, RGraph, Set.mem_ofPred_eq, mem_inter_iff, Fin.snoc_last,
      Fin.snoc_castSucc, MvPolynomial.eval_X]
    refine and_congr_right fun hθ => exists_congr fun δ => and_congr Iff.rfl (forall_congr' fun s => ?_)
    have hvec : (fun i : Fin qRet => Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) θ δ) s (σR (Fin.castAdd 2 i))) = θ := by
      ext i; simp [σR, Fin.addCases_left, Fin.snoc_castSucc]
    have h0 : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) θ δ) s (σR (Fin.natAdd qRet 0)) = s := by
      simp [σR, Fin.addCases_right, Fin.snoc_last]
    have h1 : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) θ δ) s (σR (Fin.natAdd qRet 1)) = s := by
      simp [σR, Fin.addCases_right, Fin.snoc_last]
    simp only [hvec, h0, h1, hθ, true_and]
  -- Define the 1D logarithmic-derivative limit set `Λ ⊆ Fin 1 → ℝ`:
  -- `![lam] ∈ Λ ↔ ∃ θ ∈ Θ_iso, ∀ ε > 0, ∃ η > 0, ∀ h ∈ (0, η), ∃ d,
  --   (∀ α > 0, ∃ β > 0, ∀ u, 0 < |u| < β → |(R θ (h + u) - (h + u)) - (R θ h - h) - d * u| ≤ α * |u|) ∧
  --   |h * d - lam * (R θ h - h)| ≤ ε * |R θ h - h|`
  let Dθ : (Fin qRet → ℝ) → ℝ → ℝ := fun θ s => R θ s - s
  let Λ : Set (Fin 1 → ℝ) :=
    {v | ∃ θ ∈ Θ_iso,
      ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, 0 < h → h < η →
        ∃ d : ℝ,
          (∀ α > 0, ∃ β > 0, ∀ u : ℝ, 0 < |u| → |u| < β →
            |(Dθ θ (h + u) - Dθ θ h) - d * u| ≤ α * |u|) ∧
          |h * d - v 0 * Dθ θ h| ≤ ε * |Dθ θ h|}
  -- Prove `M.IsDefinable Λ` by building from the innermost formula outward!
  -- Innermost variable vector: `(v0, θ, ε, η, h, d, rh, α, β, u, rhu)`!
  -- Actually let's use clean `Fin.snoc` steps with indices:
  -- Base: `x0 : Fin (1 + qRet) → ℝ` = `(lam, θ)`
  -- +1: `ε` (`Fin (1 + qRet + 1)`)
  -- +2: `η` (`Fin (1 + qRet + 2)`)
  -- +3: `h` (`Fin (1 + qRet + 3)`)
  -- +4: `d` (`Fin (1 + qRet + 4)`)
  -- +5: `rh` = `R θ h` (`Fin (1 + qRet + 5)`)
  -- +6: `α` (`Fin (1 + qRet + 6)`)
  -- +7: `β` (`Fin (1 + qRet + 7)`)
  -- +8: `u` (`Fin (1 + qRet + 8)`)
  -- +9: `rhu` = `R θ (h + u)` (`Fin (1 + qRet + 9)`)
  have hΛ_def : M.IsDefinable Λ := by
    let n0 := 1 + qRet
    let iLam (k : ℕ) : Fin (n0 + k) := ⟨0, by omega⟩
    let iΘ (k : ℕ) (i : Fin qRet) : Fin (n0 + k) := ⟨1 + i.1, by omega⟩
    let iEps (k : ℕ) (hk : 0 < k) : Fin (n0 + k) := ⟨n0, by omega⟩
    let iEta (k : ℕ) (hk : 1 < k) : Fin (n0 + k) := ⟨n0 + 1, by omega⟩
    let iH (k : ℕ) (hk : 2 < k) : Fin (n0 + k) := ⟨n0 + 2, by omega⟩
    let iD (k : ℕ) (hk : 3 < k) : Fin (n0 + k) := ⟨n0 + 3, by omega⟩
    let iRh (k : ℕ) (hk : 4 < k) : Fin (n0 + k) := ⟨n0 + 4, by omega⟩
    let iAlp (k : ℕ) (hk : 5 < k) : Fin (n0 + k) := ⟨n0 + 5, by omega⟩
    let iBet (k : ℕ) (hk : 6 < k) : Fin (n0 + k) := ⟨n0 + 6, by omega⟩
    let iU (k : ℕ) (hk : 7 < k) : Fin (n0 + k) := ⟨n0 + 7, by omega⟩
    let iRhu (k : ℕ) (hk : 8 < k) : Fin (n0 + k) := ⟨n0 + 8, by omega⟩
    -- Level 9 (`n0 + 9`): `(h + u)` graph match AND `|(rhu - (h + u)) - (rh - h) - d * u| ≤ α * |u|`!
    -- Wait: to express `R θ (h + u) = rhu`, add one more variable `hu = h + u` (level 10)!
    let iHu : Fin (n0 + 10) := ⟨n0 + 9, by omega⟩
    let σR10 : Fin (qRet + 2) → Fin (n0 + 10) :=
      Fin.addCases (fun i => iΘ 10 i) (fun j => if j = 0 then iHu else iRhu 10 (by omega))
    let S10 : Set (Fin (n0 + 10) → ℝ) :=
      {z | z iHu = z (iH 10 (by omega)) + z (iU 10 (by omega))} ∩
      {z | (fun r => z (σR10 r)) ∈ RGraph} ∩
      -- `|(rhu - (h + u)) - (rh - h) - d * u| ≤ α * |u|` (split on `u ≥ 0` and `u < 0` so RHS is a polynomial!)
      (({z : Fin (n0 + 10) → ℝ | 0 ≤ z (iU 10 (by omega))} ∩
        {z | |MvPolynomial.eval z ((MvPolynomial.X (iRhu 10 (by omega)) - MvPolynomial.X (iRh 10 (by omega))) -
               MvPolynomial.X (iU 10 (by omega)) - MvPolynomial.X (iD 10 (by omega)) * MvPolynomial.X (iU 10 (by omega)))| ≤
              MvPolynomial.eval z (MvPolynomial.X (iAlp 10 (by omega)) * MvPolynomial.X (iU 10 (by omega)))}) ∪
       ({z : Fin (n0 + 10) → ℝ | z (iU 10 (by omega)) < 0} ∩
        {z | |MvPolynomial.eval z ((MvPolynomial.X (iRhu 10 (by omega)) - MvPolynomial.X (iRh 10 (by omega))) -
               MvPolynomial.X (iU 10 (by omega)) - MvPolynomial.X (iD 10 (by omega)) * MvPolynomial.X (iU 10 (by omega)))| ≤
              MvPolynomial.eval z (-(MvPolynomial.X (iAlp 10 (by omega)) * MvPolynomial.X (iU 10 (by omega))))}))
    have hS10_def : M.IsDefinable S10 := by
      refine M.inter_mem (M.inter_mem ?_ (M.preimage_reindex σR10 hR_def)) (M.union_mem ?_ ?_)
      · have heq : {z : Fin (n0 + 10) → ℝ | z iHu = z (iH 10 (by omega)) + z (iU 10 (by omega))} =
            {z | MvPolynomial.eval z (MvPolynomial.X iHu - (MvPolynomial.X (iH 10 (by omega)) + MvPolynomial.X (iU 10 (by omega)))) = 0} := by
          ext z; simp [sub_eq_zero]
        rw [heq]; exact M.poly_zero_mem _ _
      · refine M.inter_mem ?_ (M.poly_abs_le_mem _ _ _)
        have : {z : Fin (n0 + 10) → ℝ | 0 ≤ z (iU 10 (by omega))} =
            {z | z (iU 10 (by omega)) < 0}ᶜ := by ext z; simp
        rw [this]; exact M.compl_mem (M.coord_lt_const_mem _ _ 0)
      · exact M.inter_mem (M.coord_lt_const_mem _ _ 0) (M.poly_abs_le_mem _ _ _)
    -- Project out `hu` and `rhu` (2 existential variables → level 8):
    let S8 : Set (Fin (n0 + 8) → ℝ) :=
      {z |
        0 < |MvPolynomial.eval z (MvPolynomial.X (iU 8 (by omega)))| →
        |MvPolynomial.eval z (MvPolynomial.X (iU 8 (by omega)))| <
          MvPolynomial.eval z (MvPolynomial.X (iBet 8 (by omega))) →
        ∃ rhu hu : ℝ, Fin.snoc (Fin.snoc z rhu) hu ∈ S10}
    have hS8_def : M.IsDefinable S8 := by
      have hproj2 : M.IsDefinable {z : Fin (n0 + 8) → ℝ | ∃ rhu hu : ℝ, Fin.snoc (Fin.snoc z rhu) hu ∈ S10} :=
        M.proj_mem (M.proj_mem hS10_def)
      have heq : S8 =
          ({z : Fin (n0 + 8) → ℝ | MvPolynomial.eval z (MvPolynomial.X (iU 8 (by omega))) = 0}ᶜ)ᶜ ∪
          ({z : Fin (n0 + 8) → ℝ | |MvPolynomial.eval z (MvPolynomial.X (iU 8 (by omega)))| <
            MvPolynomial.eval z (MvPolynomial.X (iBet 8 (by omega)))})ᶜ ∪
          {z : Fin (n0 + 8) → ℝ | ∃ rhu hu : ℝ, Fin.snoc (Fin.snoc z rhu) hu ∈ S10} := by
        ext z; simp only [S8, Set.mem_ofPred_eq, mem_union, mem_compl_iff, MvPolynomial.eval_X, abs_pos]; tauto
      rw [heq]
      exact M.union_mem (M.union_mem (M.compl_mem (M.compl_mem (M.poly_zero_mem _ _)))
        (M.compl_mem (M.poly_abs_lt_mem _ _ _))) hproj2
    -- `∀ u` (level 7), `∃ β > 0` (level 6), `∀ α > 0` (level 5):
    let S7 : Set (Fin (n0 + 7) → ℝ) := {z | 0 < z (iBet 7 (by omega)) ∧ ∀ u : ℝ, Fin.snoc z u ∈ S8}
    have hS7_def : M.IsDefinable S7 :=
      M.inter_mem (M.const_lt_coord_mem _ 0 _) (M.forall_mem hS8_def)
    let S6 : Set (Fin (n0 + 6) → ℝ) := {z | 0 < z (iAlp 6 (by omega)) → ∃ β : ℝ, Fin.snoc z β ∈ S7}
    have hS6_def : M.IsDefinable S6 :=
      M.imp_mem (M.const_lt_coord_mem _ 0 _) (M.proj_mem hS7_def)
    -- Level 5 (`(lam, θ, ε, η, h, d, rh)`): `R θ h = rh`, `∀ α, S6`, and `|h * d - lam * (rh - h)| ≤ ε * |rh - h|`!
    let σR5 : Fin (qRet + 2) → Fin (n0 + 5) :=
      Fin.addCases (fun i => iΘ 5 i) (fun j => if j = 0 then iH 5 (by omega) else iRh 5 (by omega))
    let S5 : Set (Fin (n0 + 5) → ℝ) :=
      {z | (fun r => z (σR5 r)) ∈ RGraph} ∩
      {z | ∀ α : ℝ, Fin.snoc z α ∈ S6} ∩
      (({z : Fin (n0 + 5) → ℝ | MvPolynomial.eval z (MvPolynomial.X (iH 5 (by omega)) - MvPolynomial.X (iRh 5 (by omega))) ≤ 0} ∩
        {z | |MvPolynomial.eval z (MvPolynomial.X (iH 5 (by omega)) * MvPolynomial.X (iD 5 (by omega)) -
               MvPolynomial.X (iLam 5) * (MvPolynomial.X (iRh 5 (by omega)) - MvPolynomial.X (iH 5 (by omega))))| ≤
              MvPolynomial.eval z (MvPolynomial.X (iEps 5 (by omega)) * (MvPolynomial.X (iRh 5 (by omega)) - MvPolynomial.X (iH 5 (by omega))))}) ∪
       ({z : Fin (n0 + 5) → ℝ | MvPolynomial.eval z (MvPolynomial.X (iRh 5 (by omega)) - MvPolynomial.X (iH 5 (by omega))) < 0} ∩
        {z | |MvPolynomial.eval z (MvPolynomial.X (iH 5 (by omega)) * MvPolynomial.X (iD 5 (by omega)) -
               MvPolynomial.X (iLam 5) * (MvPolynomial.X (iRh 5 (by omega)) - MvPolynomial.X (iH 5 (by omega))))| ≤
              MvPolynomial.eval z (-(MvPolynomial.X (iEps 5 (by omega)) * (MvPolynomial.X (iRh 5 (by omega)) - MvPolynomial.X (iH 5 (by omega)))))}))
    have hS5_def : M.IsDefinable S5 :=
      M.inter_mem (M.inter_mem (M.preimage_reindex σR5 hR_def) (M.forall_mem hS6_def))
        (M.union_mem (M.inter_mem (M.poly_le_zero_mem _ _) (M.poly_abs_le_mem _ _ _))
          (M.inter_mem (M.poly_lt_zero_mem _ _) (M.poly_abs_le_mem _ _ _)))
    -- Project out `rh` and `d` (level 3), `∀ h ∈ (0, η)` (level 2), `∃ η > 0` (level 1), `∀ ε > 0` (level 0):
    let S3 : Set (Fin (n0 + 3) → ℝ) :=
      {z | 0 < z (iH 3 (by omega)) → z (iH 3 (by omega)) < z (iEta 3 (by omega)) →
        ∃ d rh : ℝ, Fin.snoc (Fin.snoc z d) rh ∈ S5}
    have hS3_def : M.IsDefinable S3 :=
      M.imp_mem (M.const_lt_coord_mem _ 0 _) (M.imp_mem (M.lt_mem _ _ _) (M.proj_mem (M.proj_mem hS5_def)))
    let S2 : Set (Fin (n0 + 2) → ℝ) :=
      {z | 0 < z (iEta 2 (by omega)) ∧ ∀ h : ℝ, Fin.snoc z h ∈ S3}
    have hS2_def : M.IsDefinable S2 :=
      M.inter_mem (M.const_lt_coord_mem _ 0 _) (M.forall_mem hS3_def)
    let S1 : Set (Fin (n0 + 1) → ℝ) :=
      {z | 0 < z (iEps 1 (by omega)) → ∃ η : ℝ, Fin.snoc z η ∈ S2}
    have hS1_def : M.IsDefinable S1 :=
      M.imp_mem (M.const_lt_coord_mem _ 0 _) (M.proj_mem hS2_def)
    let S0 : Set (Fin (1 + qRet) → ℝ) :=
      {z | (fun i : Fin qRet => z (Fin.natAdd 1 i)) ∈ Θ_iso} ∩
      {z | ∀ ε : ℝ, Fin.snoc z ε ∈ S1}
    have hS0_def : M.IsDefinable S0 :=
      M.inter_mem (M.preimage_reindex _ hΘ_iso_def) (M.forall_mem hS1_def)
    have hproj := M.proj_iter qRet hS0_def
    convert hproj using 1
    ext v
    simp only [Λ, S0, S1, S2, S3, Dθ, Set.mem_ofPred_eq, mem_inter_iff]
    refine exists_congr fun θ => ?_
    have hθ_rw : (fun i : Fin qRet => Fin.append v θ (Fin.natAdd 1 i)) = θ := by
      ext i; simp [Fin.append_right]
    rw [hθ_rw]
    refine and_congr_right fun hθ_iso => forall_congr' fun ε => ?_
    have hθ_in : θ ∈ Θ := hθ_iso.1
    -- Unpack all `Fin.snoc` lookups:
    have hε_eq : Fin.snoc (α := fun _ => ℝ) (Fin.append v θ) ε (iEps 1 (by omega)) = ε := by
      have : iEps 1 (by omega) = Fin.last n0 := Fin.ext rfl
      rw [this, Fin.snoc_last]
    rw [hε_eq]
    refine imp_congr_right fun hε_pos => exists_congr fun η => ?_
    have hη_eq : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.append v θ) ε) η (iEta 2 (by omega)) = η := by
      have : iEta 2 (by omega) = Fin.last (n0 + 1) := Fin.ext rfl
      rw [this, Fin.snoc_last]
    rw [hη_eq]
    refine and_congr Iff.rfl (forall_congr' fun h => ?_)
    have hh_eq : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.append v θ) ε) η) h (iH 3 (by omega)) = h := by
      have : iH 3 (by omega) = Fin.last (n0 + 2) := Fin.ext rfl
      rw [this, Fin.snoc_last]
    have hη3_eq : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.append v θ) ε) η) h (iEta 3 (by omega)) = η := by
      have : iEta 3 (by omega) = (iEta 2 (by omega)).castSucc := Fin.ext rfl
      rw [this, Fin.snoc_castSucc, hη_eq]
    rw [hh_eq, hη3_eq]
    refine imp_congr_right fun hh_pos => imp_congr_right fun hh_lt => exists_congr fun d => ?_
    set z4 : Fin (n0 + 4) → ℝ :=
      Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.append v θ) ε) η) h) d
    have hz4_lam : z4 (iLam 4) = v 0 := by
      have h1 : iLam 4 = (Fin.castAdd qRet (0 : Fin 1)).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
      dsimp only [z4]; rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
    have hz4_θ : ∀ i : Fin qRet, z4 (iΘ 4 i) = θ i := fun i => by
      have h1 : iΘ 4 i = (Fin.natAdd 1 i).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
      dsimp only [z4]; rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
    have hz4_ε : z4 (iEps 4 (by omega)) = ε := by
      have h1 : iEps 4 (by omega) = (iEps 1 (by omega)).castSucc.castSucc.castSucc := Fin.ext rfl
      dsimp only [z4]; rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hε_eq]
    have hz4_h : z4 (iH 4 (by omega)) = h := by
      have h1 : iH 4 (by omega) = (iH 3 (by omega)).castSucc := Fin.ext rfl
      dsimp only [z4]; rw [h1, Fin.snoc_castSucc, hh_eq]
    have hz4_d : z4 (iD 4 (by omega)) = d := by
      have : iD 4 (by omega) = Fin.last (n0 + 3) := Fin.ext rfl
      dsimp only [z4]; rw [this, Fin.snoc_last]
    -- Helper: for any `rh`, simplify the inner `∀ α > 0, ...` and the `|h * d - v 0 * (rh - h)| ≤ ε * |rh - h|`!
    have h_abs_iff_gen : ∀ (c A B : ℝ),
        ((0 ≤ B ∧ |A| ≤ c * B) ∨ (B < 0 ∧ |A| ≤ -(c * B))) ↔ |A| ≤ c * |B| := by
      intro c A B
      rcases le_or_gt 0 B with hB | hB
      · simp [hB, not_lt.mpr hB, abs_of_nonneg hB]
      · simp [hB, not_le.mpr hB, abs_of_neg hB, mul_neg]
    have hS5_iff : ∀ rh : ℝ, Fin.snoc (α := fun _ => ℝ) z4 rh ∈ S5 ↔
        (rh = R θ h ∧
         (∀ α > 0, ∃ β > 0, ∀ u : ℝ, 0 < |u| → |u| < β →
           |(R θ (h + u) - (h + u) - (rh - h)) - d * u| ≤ α * |u|) ∧
         |h * d - v 0 * (rh - h)| ≤ ε * |rh - h|) := by
      intro rh
      set z5 : Fin (n0 + 5) → ℝ := Fin.snoc (α := fun _ => ℝ) z4 rh
      have hz5_lam : z5 (iLam 5) = v 0 := by
        have : iLam 5 = (iLam 4).castSucc := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_castSucc, hz4_lam]
      have hz5_θ : ∀ i : Fin qRet, z5 (iΘ 5 i) = θ i := fun i => by
        have : iΘ 5 i = (iΘ 4 i).castSucc := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_castSucc, hz4_θ i]
      have hz5_ε : z5 (iEps 5 (by omega)) = ε := by
        have : iEps 5 (by omega) = (iEps 4 (by omega)).castSucc := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_castSucc, hz4_ε]
      have hz5_h : z5 (iH 5 (by omega)) = h := by
        have : iH 5 (by omega) = (iH 4 (by omega)).castSucc := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_castSucc, hz4_h]
      have hz5_d : z5 (iD 5 (by omega)) = d := by
        have : iD 5 (by omega) = (iD 4 (by omega)).castSucc := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_castSucc, hz4_d]
      have hz5_rh : z5 (iRh 5 (by omega)) = rh := by
        have : iRh 5 (by omega) = Fin.last (n0 + 4) := Fin.ext rfl
        dsimp only [z5]; rw [this, Fin.snoc_last]
      have hR5_iff : (fun r => z5 (σR5 r)) ∈ RGraph ↔ rh = R θ h := by
        have hvec : (fun i : Fin qRet => z5 (σR5 (Fin.castAdd 2 i))) = θ := by
          ext i; simp [σR5, Fin.addCases_left, hz5_θ]
        have h0 : z5 (σR5 (Fin.natAdd qRet 0)) = h := by
          simp [σR5, Fin.addCases_right, hz5_h]
        have h1 : z5 (σR5 (Fin.natAdd qRet 1)) = rh := by
          simp [σR5, Fin.addCases_right, hz5_rh]
        simp only [RGraph, Set.mem_ofPred_eq, hvec, h0, h1, hθ_in, true_and, eq_comm]
      have hB5_iff : ((h - rh ≤ 0 ∧ |h * d - v 0 * (rh - h)| ≤ ε * (rh - h)) ∨
          (rh - h < 0 ∧ |h * d - v 0 * (rh - h)| ≤ -(ε * (rh - h)))) ↔
          |h * d - v 0 * (rh - h)| ≤ ε * |rh - h| := by
        have hsub : (h - rh ≤ 0) ↔ (0 ≤ rh - h) := by constructor <;> intro h1 <;> linarith
        rw [hsub]
        exact h_abs_iff_gen ε (h * d - v 0 * (rh - h)) (rh - h)
      have hA5_iff : (∀ α : ℝ, Fin.snoc (α := fun _ => ℝ) z5 α ∈ S6) ↔
          (∀ α > 0, ∃ β > 0, ∀ u : ℝ, 0 < |u| → |u| < β →
            |(R θ (h + u) - (h + u) - (rh - h)) - d * u| ≤ α * |u|) := by
        refine forall_congr' fun α => ?_
        have hα_eq : Fin.snoc (α := fun _ => ℝ) z5 α (iAlp 6 (by omega)) = α := by
          have : iAlp 6 (by omega) = Fin.last (n0 + 5) := Fin.ext rfl
          rw [this, Fin.snoc_last]
        simp only [S6, Set.mem_ofPred_eq, hα_eq]
        refine imp_congr_right fun hα_pos => exists_congr fun β => ?_
        have hβ_eq : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) z5 α) β (iBet 7 (by omega)) = β := by
          have : iBet 7 (by omega) = Fin.last (n0 + 6) := Fin.ext rfl
          rw [this, Fin.snoc_last]
        simp only [S7, Set.mem_ofPred_eq, hβ_eq]
        refine and_congr Iff.rfl (forall_congr' fun u => ?_)
        set z8 : Fin (n0 + 8) → ℝ :=
          Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) z5 α) β) u
        have hz8_u : z8 (iU 8 (by omega)) = u := by
          have : iU 8 (by omega) = Fin.last (n0 + 7) := Fin.ext rfl
          dsimp only [z8]; rw [this, Fin.snoc_last]
        have hz8_β : z8 (iBet 8 (by omega)) = β := by
          have : iBet 8 (by omega) = (iBet 7 (by omega)).castSucc := Fin.ext rfl
          dsimp only [z8]; rw [this, Fin.snoc_castSucc, hβ_eq]
        simp only [S8, Set.mem_ofPred_eq, MvPolynomial.eval_X, hz8_u, hz8_β]
        refine imp_congr_right fun hu0 => imp_congr_right fun huβ => ?_
        have h10_iff : (∃ rhu hu : ℝ, Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) z8 rhu) hu ∈ S10) ↔
            |(R θ (h + u) - (h + u) - (rh - h)) - d * u| ≤ α * |u| := by
          have hz8_θ : ∀ i : Fin qRet, z8 (iΘ 8 i) = θ i := fun i => by
            have : iΘ 8 i = (iΘ 5 i).castSucc.castSucc.castSucc := Fin.ext rfl
            dsimp only [z8]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hz5_θ]
          have hz8_h : z8 (iH 8 (by omega)) = h := by
            have : iH 8 (by omega) = (iH 5 (by omega)).castSucc.castSucc.castSucc := Fin.ext rfl
            dsimp only [z8]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hz5_h]
          have hz8_d : z8 (iD 8 (by omega)) = d := by
            have : iD 8 (by omega) = (iD 5 (by omega)).castSucc.castSucc.castSucc := Fin.ext rfl
            dsimp only [z8]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hz5_d]
          have hz8_rh : z8 (iRh 8 (by omega)) = rh := by
            have : iRh 8 (by omega) = (iRh 5 (by omega)).castSucc.castSucc.castSucc := Fin.ext rfl
            dsimp only [z8]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hz5_rh]
          have hz8_α : z8 (iAlp 8 (by omega)) = α := by
            have : iAlp 8 (by omega) = (iAlp 6 (by omega)).castSucc.castSucc := Fin.ext rfl
            dsimp only [z8]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hα_eq]
          constructor
          · rintro ⟨rhu, hu, h10⟩
            set z10 : Fin (n0 + 10) → ℝ := Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) z8 rhu) hu
            have h10_hu : z10 iHu = hu := by
              have : iHu = Fin.last (n0 + 9) := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_last]
            have h10_rhu : z10 (iRhu 10 (by omega)) = rhu := by
              have : iRhu 10 (by omega) = (Fin.last (n0 + 8)).castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_last]
            have h10_u : z10 (iU 10 (by omega)) = u := by
              have : iU 10 (by omega) = (iU 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_u]
            have h10_h : z10 (iH 10 (by omega)) = h := by
              have : iH 10 (by omega) = (iH 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_h]
            have h10_d : z10 (iD 10 (by omega)) = d := by
              have : iD 10 (by omega) = (iD 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_d]
            have h10_rh : z10 (iRh 10 (by omega)) = rh := by
              have : iRh 10 (by omega) = (iRh 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_rh]
            have h10_α : z10 (iAlp 10 (by omega)) = α := by
              have : iAlp 10 (by omega) = (iAlp 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_α]
            have h10_θ : ∀ i : Fin qRet, z10 (iΘ 10 i) = θ i := fun i => by
              have : iΘ 10 i = (iΘ 8 i).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_θ]
            simp only [S10, RGraph, Set.mem_ofPred_eq, mem_inter_iff, mem_union, map_sub,
              map_mul, map_neg, MvPolynomial.eval_X, h10_hu, h10_rhu, h10_u, h10_h, h10_d,
              h10_rh, h10_α] at h10
            have hhu_eq : hu = h + u := h10.1.1
            have hrhu_eq : R θ hu = rhu := by
              have hrg := h10.1.2.2
              have hvec : (fun i : Fin qRet => z10 (σR10 (Fin.castAdd 2 i))) = θ := by
                ext i; simp [σR10, Fin.addCases_left, h10_θ]
              have h0 : z10 (σR10 (Fin.natAdd qRet 0)) = hu := by
                simp [σR10, Fin.addCases_right, h10_hu]
              have h1 : z10 (σR10 (Fin.natAdd qRet 1)) = rhu := by
                simp [σR10, Fin.addCases_right, h10_rhu]
              simpa [hvec, h0, h1] using hrg
            have hineq := (h_abs_iff_gen α ((rhu - rh) - u - d * u) u).mp h10.2
            rw [← hrhu_eq, hhu_eq] at hineq
            convert hineq using 2; ring
          · intro hineq
            refine ⟨R θ (h + u), h + u, ?_⟩
            set z10 : Fin (n0 + 10) → ℝ := Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) z8 (R θ (h + u))) (h + u)
            have h10_hu : z10 iHu = h + u := by
              have : iHu = Fin.last (n0 + 9) := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_last]
            have h10_rhu : z10 (iRhu 10 (by omega)) = R θ (h + u) := by
              have : iRhu 10 (by omega) = (Fin.last (n0 + 8)).castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_last]
            have h10_u : z10 (iU 10 (by omega)) = u := by
              have : iU 10 (by omega) = (iU 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_u]
            have h10_h : z10 (iH 10 (by omega)) = h := by
              have : iH 10 (by omega) = (iH 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_h]
            have h10_d : z10 (iD 10 (by omega)) = d := by
              have : iD 10 (by omega) = (iD 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_d]
            have h10_rh : z10 (iRh 10 (by omega)) = rh := by
              have : iRh 10 (by omega) = (iRh 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_rh]
            have h10_α : z10 (iAlp 10 (by omega)) = α := by
              have : iAlp 10 (by omega) = (iAlp 8 (by omega)).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_α]
            have h10_θ : ∀ i : Fin qRet, z10 (iΘ 10 i) = θ i := fun i => by
              have : iΘ 10 i = (iΘ 8 i).castSucc.castSucc := Fin.ext rfl
              dsimp only [z10]; rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hz8_θ]
            simp only [S10, RGraph, Set.mem_ofPred_eq, mem_inter_iff, mem_union, map_sub,
              map_mul, map_neg, MvPolynomial.eval_X, h10_hu, h10_rhu, h10_u, h10_h, h10_d,
              h10_rh, h10_α]
            refine ⟨⟨trivial, ?_⟩, ?_⟩
            · have hvec : (fun i : Fin qRet => z10 (σR10 (Fin.castAdd 2 i))) = θ := by
                ext i; simp [σR10, Fin.addCases_left, h10_θ]
              have h0 : z10 (σR10 (Fin.natAdd qRet 0)) = h + u := by
                simp [σR10, Fin.addCases_right, h10_hu]
              have h1 : z10 (σR10 (Fin.natAdd qRet 1)) = R θ (h + u) := by
                simp [σR10, Fin.addCases_right, h10_rhu]
              simp [hvec, h0, h1, hθ_in]
            · exact (h_abs_iff_gen α ((R θ (h + u) - rh) - u - d * u) u).mpr
                (by convert hineq using 2; ring)
        exact h10_iff
      simp only [S5, Set.mem_ofPred_eq, mem_inter_iff, mem_union, map_sub, map_mul, map_neg,
        MvPolynomial.eval_X, hz5_lam, hz5_ε, hz5_h, hz5_d, hz5_rh]
      rw [hR5_iff, hA5_iff, hB5_iff]
      tauto
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨R θ h, (hS5_iff (R θ h)).mpr ⟨rfl, h1, h2⟩⟩
    · rintro ⟨rh, hrh⟩
      obtain ⟨rfl, h1, h2⟩ := (hS5_iff rh).mp hrh
      exact ⟨h1, h2⟩
  -- Show every `lam` with `![lam] ∈ Λ` is a natural number (`analyticOrderNatAt (Dθ θ) 0`):
  have hΛ_nat : ∀ lam : ℝ, ![lam] ∈ Λ → ∃ k : ℕ, lam = (k : ℝ) := by
    intro lam hlam
    rcases hlam with ⟨θ, hθ_iso, hlim_prop⟩
    have hD_an : AnalyticAt ℝ (Dθ θ) 0 := (hR_an θ hθ_iso.1).2.sub analyticAt_id
    have hD0 : Dθ θ 0 = 0 := by simp [Dθ, (hR_an θ hθ_iso.1).1]
    have hord_ne : analyticOrderAt (Dθ θ) 0 ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      obtain ⟨δ₁, hδ₁, hδ₁_zero⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨_, δ₂, hδ₂, hδ₂_ne⟩ := hθ_iso
      set s := min (δ₁ / 2) (δ₂ / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ₁) (half_pos hδ₂)
      have hs_ne := hδ₂_ne s (by rwa [abs_of_pos hs_pos]) (by
        rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
      have hs_zero : Dθ θ s = 0 := hδ₁_zero (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
      exact hs_ne (sub_eq_zero.mp hs_zero)
    have htend1 := tendsto_logDeriv_mul_eq_analyticOrderNatAt hD_an hD0 hord_ne
    -- Show `Tendsto (fun h => h * deriv (Dθ θ) h / Dθ θ h) (𝓝[>] 0) (𝓝 lam)` from `hlim_prop`!
    have htend2 : Tendsto (fun h : ℝ => h * deriv (Dθ θ) h / Dθ θ h) (𝓝[>] (0 : ℝ)) (𝓝 lam) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη, hprop⟩ := hlim_prop (ε / 2) (half_pos hε)
      obtain ⟨δ₁, hδ₁, hδ₁_an⟩ := Metric.eventually_nhds_iff.mp hD_an.eventually_analyticAt
      obtain ⟨_, δ₂, hδ₂, hδ₂_ne⟩ := hθ_iso
      set δ := min η (min δ₁ δ₂)
      have hδ_pos : 0 < δ := lt_min hη (lt_min hδ₁ hδ₂)
      have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
      filter_upwards [hmem] with h ⟨hh0, hhδ⟩
      have hhη : h < η := lt_of_lt_of_le hhδ (min_le_left _ _)
      have hhδ₁ : dist h 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact lt_of_lt_of_le hhδ (le_trans (min_le_right _ _) (min_le_left _ _))
      have hhδ₂ : |h| < δ₂ := by
        rw [abs_of_pos hh0]
        exact lt_of_lt_of_le hhδ (le_trans (min_le_right _ _) (min_le_right _ _))
      have hDh_ne : Dθ θ h ≠ 0 := sub_ne_zero.mpr (hδ₂_ne h (by rwa [abs_of_pos hh0]) hhδ₂)
      obtain ⟨d, hd_deriv, hd_bound⟩ := hprop h hh0 hhη
      -- By `hd_deriv`, `HasDerivAt (Dθ θ) d h`, so `d = deriv (Dθ θ) h`!
      have hHasD : HasDerivAt (Dθ θ) d h := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        rw [Metric.tendsto_nhds]
        intro α hα
        obtain ⟨β, hβ, hβ_prop⟩ := hd_deriv (α / 2) (half_pos hα)
        have hmem_u : {u : ℝ | 0 < |u| ∧ |u| < β} ∈ 𝓝[≠] (0 : ℝ) := by
          change ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < |u| ∧ |u| < β
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          exact ⟨β, hβ, fun u hu hne => ⟨abs_pos.mpr hne, by simpa [Real.dist_eq] using hu⟩⟩
        filter_upwards [hmem_u] with u ⟨hu0, huβ⟩
        have hb := hβ_prop u hu0 huβ
        rw [Real.dist_eq, smul_eq_mul]
        have hu_ne : u ≠ 0 := abs_pos.mp hu0
        have hrew : u⁻¹ * (Dθ θ (h + u) - Dθ θ h) - d =
            ((Dθ θ (h + u) - Dθ θ h) - d * u) / u := by field_simp [hu_ne]
        rw [hrew, abs_div]
        have hle : |Dθ θ (h + u) - Dθ θ h - d * u| / |u| ≤ α / 2 :=
          (div_le_iff₀ hu0).mpr hb
        linarith
      have hd_eq : d = deriv (Dθ θ) h := hHasD.deriv.symm
      rw [Real.dist_eq]
      have hrew : h * deriv (Dθ θ) h / Dθ θ h - lam =
          (h * d - lam * Dθ θ h) / Dθ θ h := by rw [hd_eq]; field_simp [hDh_ne]
      rw [hrew, abs_div]
      have hbound : |h * d - lam * Dθ θ h| ≤ (ε / 2) * |Dθ θ h| := by
        simpa using hd_bound
      have hle : |h * d - lam * Dθ θ h| / |Dθ θ h| ≤ ε / 2 :=
        (div_le_iff₀ (abs_pos.mpr hDh_ne)).mpr hbound
      linarith
    have heq_lim : lam = (analyticOrderNatAt (Dθ θ) 0 : ℝ) :=
      tendsto_nhds_unique htend2 (by simpa using htend1)
    exact ⟨analyticOrderNatAt (Dθ θ) 0, heq_lim⟩
  have hΛ_fin : {lam : ℝ | ![lam] ∈ Λ}.Finite :=
    ominimal_definable_nat_subset_finite M hΛ_def hΛ_nat
  -- Extract a uniform natural bound `K₀` on `{lam | ![lam] ∈ Λ}`!
  let Λnat : Finset ℕ := hΛ_fin.toFinset.image (fun x => Nat.ceil x)
  let K₀ : ℕ := Λnat.sup id
  have hK₀_bound : ∀ k : ℕ, ![(k : ℝ)] ∈ Λ → k ≤ K₀ := by
    intro k hk
    have hmem : (k : ℝ) ∈ hΛ_fin.toFinset := hΛ_fin.mem_toFinset.mpr hk
    have hmem_nat : Nat.ceil (k : ℝ) ∈ Λnat := Finset.mem_image_of_mem _ hmem
    have hceil : Nat.ceil (k : ℝ) = k := Nat.ceil_natCast k
    rw [hceil] at hmem_nat
    exact Finset.le_sup (f := id) hmem_nat
  -- For every `p` and every isolated separating orbit `O`, `orbitMultiplicity (F.eval p) O ≤ K₀`!
  have hmult_le : ∀ (p : P.carrier) (O : Set S.carrier),
      IsIsolatedPeriodicOrbit (F.eval p) O → IsSeparatingPeriodicOrbit (F.eval p) O →
      orbitMultiplicity (F.eval p) O ≤ (K₀ : ℕ∞) := by
    intro p O hIso hSep
    obtain ⟨θ, hθ, δ, _, hRet⟩ := hR_cover p O hIso hSep
    obtain ⟨η, hη, hη_ne⟩ := isolated_return_zero_isolated hIso hRet
    have hθ_iso : θ ∈ Θ_iso := ⟨hθ, η, hη, hη_ne⟩
    have hD_an : AnalyticAt ℝ (Dθ θ) 0 := (hR_an θ hθ).2.sub analyticAt_id
    have hD0 : Dθ θ 0 = 0 := by simp [Dθ, (hR_an θ hθ).1]
    have hord_ne : analyticOrderAt (Dθ θ) 0 ≠ ⊤ := by
      intro htop
      obtain ⟨δ₁, hδ₁, hδ₁_zero⟩ := Metric.eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp htop)
      set s := min (δ₁ / 2) (η / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ₁) (half_pos hη)
      have hs_ne := hη_ne s (by rwa [abs_of_pos hs_pos]) (by
        rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη))
      have hs_zero : Dθ θ s = 0 := hδ₁_zero (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
      exact hs_ne (sub_eq_zero.mp hs_zero)
    set k := analyticOrderNatAt (Dθ θ) 0
    have hk_in_Λ : ![(k : ℝ)] ∈ Λ := by
      refine ⟨θ, hθ_iso, fun ε hε => ?_⟩
      have htend := tendsto_logDeriv_mul_eq_analyticOrderNatAt hD_an hD0 hord_ne
      rw [Metric.tendsto_nhds] at htend
      have hev1 := htend ε hε
      have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), AnalyticAt ℝ (Dθ θ) h :=
        nhdsWithin_le_nhds hD_an.eventually_analyticAt
      have hev3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), Dθ θ h ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hη] with h ⟨hh0, hhη⟩
        exact sub_ne_zero.mpr (hη_ne h (by rwa [abs_of_pos hh0]) (by rwa [abs_of_pos hh0]))
      have hall := Filter.inter_mem hev1 (Filter.inter_mem hev2 hev3)
      rw [mem_nhdsGT_iff_exists_Ioo_subset] at hall
      obtain ⟨η', hη', hsub⟩ := hall
      refine ⟨η', hη', fun h hh0 hhη' => ?_⟩
      obtain ⟨hclose, hDan_h, hDh_ne⟩ := hsub ⟨hh0, hhη'⟩
      refine ⟨deriv (Dθ θ) h, ?_, ?_⟩
      · intro α hα
        have hd := hDan_h.differentiableAt.hasDerivAt
        have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd
        rw [Metric.tendsto_nhds] at hlim
        have hevu := hlim α hα
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevu
        obtain ⟨β, hβ, hβ_prop⟩ := hevu
        refine ⟨β, hβ, fun u hu0 huβ => ?_⟩
        have hu_ne : u ≠ 0 := abs_pos.mp hu0
        have hdist := hβ_prop (by simpa [Real.dist_eq] using huβ) hu_ne
        rw [Real.dist_eq, smul_eq_mul] at hdist
        have hrew : u⁻¹ * (Dθ θ (h + u) - Dθ θ h) - deriv (Dθ θ) h =
            ((Dθ θ (h + u) - Dθ θ h) - deriv (Dθ θ) h * u) / u := by field_simp [hu_ne]
        rw [hrew, abs_div] at hdist
        exact le_of_lt ((div_lt_iff₀ hu0).mp hdist)
      · dsimp only [Set.mem_ofPred_eq] at hclose
        rw [Real.dist_eq, zero_add] at hclose
        have hrew : h * deriv (Dθ θ) h / Dθ θ h - (k : ℝ) =
            (h * deriv (Dθ θ) h - (k : ℝ) * Dθ θ h) / Dθ θ h := by
          rw [sub_div, mul_div_cancel_right₀ _ hDh_ne]
        rw [hrew, abs_div] at hclose
        have hle := le_of_lt ((div_lt_iff₀ (abs_pos.mpr hDh_ne)).mp hclose)
        simpa [Matrix.cons_val_zero] using hle
    have hk_le : k ≤ K₀ := hK₀_bound k hk_in_Λ
    have hmult_le_ord : orbitMultiplicity (F.eval p) O ≤ analyticOrderAt (Dθ θ) 0 :=
      sInf_le ⟨R θ, δ, hRet, rfl⟩
    calc orbitMultiplicity (F.eval p) O
        ≤ analyticOrderAt (Dθ θ) 0 := hmult_le_ord
      _ = (k : ℕ∞) := (ENat.natCast_toNat hord_ne).symm
      _ ≤ (K₀ : ℕ∞) := by exact_mod_cast hk_le
  -- 3. Combine count bound `N₀` and order bound `K₀` to get `C = N₀ * K₀`!
  refine ⟨N₀ * K₀, fun p s hs => ?_⟩
  have hs_sub : (s : Set (Set S.carrier)) ⊆
      {O : Set S.carrier | IsIsolatedPeriodicOrbit (F.eval p) O ∧ IsSeparatingPeriodicOrbit (F.eval p) O} :=
    fun O hO => hs O hO
  have hs_card : (s.card : ℕ∞) ≤ (N₀ : ℕ∞) := by
    calc (s.card : ℕ∞) = (s : Set (Set S.carrier)).encard := (Set.encard_coe_eq_coe_finsetCard s).symm
      _ ≤ _ := Set.encard_le_encard hs_sub
      _ ≤ (N₀ : ℕ∞) := hN₀ p
  have hs_card_nat : s.card ≤ N₀ := by exact_mod_cast hs_card
  calc (∑ O ∈ s, orbitMultiplicity (F.eval p) O)
      ≤ ∑ _O ∈ s, (K₀ : ℕ∞) := Finset.sum_le_sum fun O hO => hmult_le p O (hs O hO).1 (hs O hO).2
    _ = ((s.card * K₀ : ℕ) : ℕ∞) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N₀ * K₀ : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_le_mul_right K₀ hs_card_nat

end SurfaceCycles
