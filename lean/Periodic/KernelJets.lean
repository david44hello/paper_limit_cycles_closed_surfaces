-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.KernelJets

/-- The first derivative in the positive state variable. -/
def first (K : Kernel) (z h : ℝ) : ℝ :=
  match K with
  | .reciprocal => -(1 / (z + h)^2)
  | .radical => 1 / (2 * √(z + h^2))

/-- The second derivative in the positive state variable. -/
def second (K : Kernel) (z h : ℝ) : ℝ :=
  match K with
  | .reciprocal => 2 / (z + h)^3
  | .radical => -(1 / (4 * (√(z + h^2))^3))

/-- The value and the first two state derivatives, indexed by their order. -/
def jet (j : Fin 3) (K : Kernel) (z h : ℝ) : ℝ :=
  ![K.eval z h, first K z h, second K z h] j

@[simp] theorem jet_zero (K : Kernel) (z h : ℝ) : jet 0 K z h = K.eval z h := rfl
@[simp] theorem jet_one (K : Kernel) (z h : ℝ) : jet 1 K z h = first K z h := rfl
@[simp] theorem jet_two (K : Kernel) (z h : ℝ) : jet 2 K z h = second K z h := rfl

variable {z h a b : ℝ}

theorem hasDerivAt_eval (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    HasDerivAt (fun w => K.eval w h) (first K z h) z := by
  cases K with
  | reciprocal =>
    have hp : 0 < z + h := by positivity
    simpa only [Kernel.eval, first, one_div, neg_div] using
      ((hasDerivAt_id' z).add_const h).fun_inv hp.ne'
  | radical =>
    have hp : 0 < z + h^2 := by positivity
    exact (((hasDerivAt_id' z).add_const (h^2)).sqrt hp.ne').sub_const h

theorem hasDerivAt_first (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    HasDerivAt (fun w => first K w h) (second K z h) z := by
  cases K with
  | reciprocal =>
    have hp : 0 < z + h := by positivity
    have hd := ((hasDerivAt_id' z).add_const h).fun_pow 2
    simp only [first, second, one_div]
    apply (hd.fun_inv (pow_ne_zero 2 hp.ne')).neg.congr_deriv
    norm_num
    field_simp
  | radical =>
    have hp : 0 < z + h^2 := by positivity
    have hr : 0 < √(z + h^2) := Real.sqrt_pos.2 hp
    have hd := ((hasDerivAt_id' z).add_const (h^2)).sqrt hp.ne'
    simp only [first, second, one_div]
    apply ((hd.const_mul 2).fun_inv (mul_pos two_pos hr).ne').congr_deriv
    field_simp
    ring

theorem differentiableAt_eval (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    DifferentiableAt ℝ (fun w => K.eval w h) z :=
  (hasDerivAt_eval K hz hh).differentiableAt

theorem differentiableOn_eval (K : Kernel) (hh : 0 ≤ h) :
    DifferentiableOn ℝ (fun w => K.eval w h) (Ioi 0) :=
  fun _ hz => (differentiableAt_eval K hz hh).differentiableWithinAt

theorem deriv_eval (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    deriv (fun w => K.eval w h) z = first K z h :=
  (hasDerivAt_eval K hz hh).deriv

/-- On a neighborhood of a positive state, the first formula agrees with the
actual derivative, so it can be differentiated once more. -/
theorem hasDerivAt_deriv_eval (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    HasDerivAt (deriv (fun w => K.eval w h)) (second K z h) z := by
  apply (hasDerivAt_first K hz hh).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with w hw using deriv_eval K hw hh

theorem iteratedDeriv_two_eval (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    iteratedDeriv 2 (fun w => K.eval w h) z = second K z h := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_eval K hz hh).deriv

theorem jet_eq_iteratedDeriv (j : Fin 3) (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    jet j K z h = iteratedDeriv j.val (fun w => K.eval w h) z := by
  fin_cases j
  · exact (congrFun (iteratedDeriv_zero (f := fun w => K.eval w h)) z).symm
  · change first K z h = iteratedDeriv 1 _ _
    rw [iteratedDeriv_one, deriv_eval K hz hh]
  · exact (iteratedDeriv_two_eval K hz hh).symm

/-- The formulas are jointly differentiable even at a parameter of zero,
since the positive state keeps the denominators and radicand positive. -/
theorem differentiableAt_jet (j : Fin 3) (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => jet j K p.1 p.2) (z, h) := by
  fin_cases j <;> cases K <;>
    simp [jet, Kernel.eval, first, second] <;> fun_prop (disch := positivity)

theorem continuousAt_jet (j : Fin 3) (K : Kernel) (hz : 0 < z) (hh : 0 ≤ h) :
    ContinuousAt (fun p : ℝ × ℝ => jet j K p.1 p.2) (z, h) :=
  (differentiableAt_jet j K hz hh).continuousAt

theorem continuousOn_jet (j : Fin 3) (K : Kernel) :
    ContinuousOn (fun p : ℝ × ℝ => jet j K p.1 p.2) (Ioi 0 ×ˢ Ici 0) :=
  fun _ hp => (continuousAt_jet j K hp.1 hp.2).continuousWithinAt

theorem continuousOn_iteratedDeriv_eval (j : Fin 3) (K : Kernel) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j.val (fun w => K.eval w p.2) p.1)
      (Ioi 0 ×ˢ Ici 0) :=
  (continuousOn_jet j K).congr fun _ hp => (jet_eq_iteratedDeriv j K hp.1 hp.2).symm

/-- The scalar estimates on a compact positive state interval. -/
def ScalarBounds : Prop :=
  ∀ {a b : ℝ}, 0 < a → a ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ Icc a b, ∀ h : ℝ, 0 ≤ h →
      let r := Real.sqrt (z + h^2)
      1 / (z + h) ≤ C / (1 + h) ∧ 1 / (z + h)^2 ≤ C / (1 + h) ∧ 2 / (z + h)^3 ≤ C / (1 + h) ∧
      r - h ≤ C / (1 + h) ∧ 1 / (2 * r) ≤ C / (1 + h) ∧ 1 / (4 * r^3) ≤ C / (1 + h)

/-- A single constant works simultaneously for both kernels and all three orders. -/
theorem exists_jet_bound (bounds : ScalarBounds) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel, ∀ j : Fin 3, ∀ z ∈ Icc a b, ∀ h : ℝ, 0 ≤ h →
      |jet j K z h| ≤ C / (1 + h) := by
  obtain ⟨C, hC, hbound⟩ := bounds ha hab
  refine ⟨C, hC, ?_⟩
  intro K j z hz h hh
  have hz' := ha.trans_le hz.1
  obtain ⟨hrec, hrec₁, hrec₂, hrad, hrad₁, hrad₂⟩ := hbound z hz h hh
  have hr : 0 ≤ √(z + h^2) - h :=
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hz'.le))
  cases K <;> fin_cases j <;> dsimp [jet, Kernel.eval, first, second]
  all_goals
    simp (disch := positivity) only [abs_neg, abs_of_nonneg]
    assumption

theorem exists_iteratedDeriv_bound (bounds : ScalarBounds) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel, ∀ j : Fin 3, ∀ z ∈ Icc a b, ∀ h : ℝ, 0 ≤ h →
      |iteratedDeriv j.val (fun w => K.eval w h) z| ≤ C / (1 + h) := by
  obtain ⟨C, hC, hbound⟩ := exists_jet_bound bounds ha hab
  refine ⟨C, hC, ?_⟩
  intro K j z hz h hh
  rw [← jet_eq_iteratedDeriv j K (ha.trans_le hz.1) hh]
  exact hbound K j z hz h hh

/-- Uniform continuity on a compact rectangle controls the whole state
interval as the nonnegative parameter tends to its limiting value. -/
theorem tendstoUniformlyOn_jet (j : Fin 3) (K : Kernel) (ha : 0 < a) (hh : 0 ≤ h) :
    TendstoUniformlyOn (fun h' z => jet j K z h') (fun z => jet j K z h)
      (𝓝[Ici 0] h) (Icc a b) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => jet j K p.2 p.1)
      (Icc 0 (h + 1) ×ˢ Icc a b) := by
    intro p hp
    exact ((continuousAt_jet j K (ha.trans_le hp.2.1) hp.1.1).comp
      (f := Prod.swap) continuous_swap.continuousAt).continuousWithinAt
  have he : 𝓝[Icc 0 (h + 1)] h = 𝓝[Ici 0] h := by
    rw [← Ici_inter_Iic]
    exact nhdsWithin_inter_of_mem'
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one h)))
  rw [← he]
  exact UniformContinuousOn.tendstoUniformlyOn (F := fun h' z => jet j K z h')
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc)
    ⟨hh, (lt_add_one h).le⟩

theorem tendstoUniformlyOn_iteratedDeriv_eval (j : Fin 3) (K : Kernel)
    (ha : 0 < a) (hh : 0 ≤ h) :
    TendstoUniformlyOn (fun h' => iteratedDeriv j.val (fun w => K.eval w h'))
      (iteratedDeriv j.val (fun w => K.eval w h)) (𝓝[Ici 0] h) (Icc a b) := by
  intro u hu
  filter_upwards [tendstoUniformlyOn_jet (b := b) j K ha hh u hu, self_mem_nhdsWithin]
    with h' hclose hh' z hz
  have hz' := ha.trans_le hz.1
  rw [← jet_eq_iteratedDeriv j K hz' hh, ← jet_eq_iteratedDeriv j K hz' hh']
  exact hclose z hz

variable {ι : Type*} {l : Filter ι} {g : ι → ℝ}

/-- The approximating parameters need only be eventually nonnegative. -/
theorem tendstoUniformlyOn_jet_comp (j : Fin 3) (K : Kernel) (ha : 0 < a) (hh : 0 ≤ h)
    (hg : Tendsto g l (𝓝 h)) (hg' : ∀ᶠ i in l, 0 ≤ g i) :
    TendstoUniformlyOn (fun i z => jet j K z (g i)) (fun z => jet j K z h) l (Icc a b) := by
  have ht : Tendsto g l (𝓝[Ici 0] h) := tendsto_nhdsWithin_iff.mpr ⟨hg, hg'⟩
  exact fun u hu => ht.eventually (tendstoUniformlyOn_jet (b := b) j K ha hh u hu)

/-- The same indices give the required accuracy for every order on the entire interval. -/
theorem eventually_abs_jet_sub_lt (K : Kernel) (ha : 0 < a) (hh : 0 ≤ h)
    (hg : Tendsto g l (𝓝 h)) (hg' : ∀ᶠ i in l, 0 ≤ g i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ j : Fin 3, ∀ z ∈ Icc a b, |jet j K z (g i) - jet j K z h| < ε := by
  refine eventually_all.mpr fun j => ?_
  have ht := tendstoUniformlyOn_jet_comp (b := b) j K ha hh hg hg'
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi z hz
  rw [abs_sub_comm, ← Real.dist_eq]
  exact hi z hz

end Periodic.KernelJets
