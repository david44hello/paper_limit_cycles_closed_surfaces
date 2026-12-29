-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Autonomous
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

private abbrev LiftedState := Fin 4 → ℝ

/-- A trajectory stays in the analytic locus of the vector field. The unordered
interval allows both forward and backward motion from the same initial state. -/
private def IsTrajectory (v : LiftedState → LiftedState) (y : LiftedState) (s : ℝ)
    (γ : ℝ → LiftedState) : Prop :=
  γ 0 = y ∧ ∀ r ∈ uIcc 0 s,
    AnalyticAt ℝ v (γ r) ∧ HasDerivAt γ (v (γ r)) r

/-- Agreement is locally constant along the interval. At a point of agreement
both curves lie locally in a common Lipschitz neighborhood, so uniqueness
applies on the short interval in either direction. -/
private theorem trajectory_unique {v : LiftedState → LiftedState} {y : LiftedState}
    {s : ℝ} {γ σ : ℝ → LiftedState} (hγ : IsTrajectory v y s γ) (hσ : IsTrajectory v y s σ) :
    γ s = σ s := by
  have hlocal : ∀ r ∈ uIcc 0 s, ∀ᶠ t in 𝓝[uIcc 0 s] r, γ r = σ r ↔ γ t = σ t := by
    intro r hr
    have hc := (hγ.2 r hr).2.continuousAt
    have hd := (hσ.2 r hr).2.continuousAt
    by_cases he : γ r = σ r
    · obtain ⟨K, W, hW, hLip⟩ := (hγ.2 r hr).1.contDiffAt.exists_lipschitzOnWith
      have hnear : ∀ᶠ t in 𝓝 r, γ t ∈ W ∧ σ t ∈ W :=
        (hc.eventually hW).and (hd.eventually (he ▸ hW))
      obtain ⟨l, u, hru, hu⟩ := hnear.exists_Ioo_subset
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hru)] with t ht htu
      refine iff_of_true he ?_
      have hsub := uIcc_subset_uIcc hr ht
      have hmem := (ordConnected_Ioo.uIcc_subset hru htu).trans hu
      have hγ' := fun q (hq : q ∈ uIcc r t) ↦ (hγ.2 q (hsub hq)).2
      have hσ' := fun q (hq : q ∈ uIcc r t) ↦ (hσ.2 q (hsub hq)).2
      rcases le_total r t with hrt | htr
      · rw [uIcc_of_le hrt] at hγ' hσ' hmem
        exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ v) (s := fun _ ↦ W)
          (fun _ _ ↦ hLip) (HasDerivAt.continuousOn hγ')
          (fun q hq ↦ (hγ' q (Ico_subset_Icc_self hq)).hasDerivWithinAt)
          (fun _ hq ↦ (hmem (Ico_subset_Icc_self hq)).1) (HasDerivAt.continuousOn hσ')
          (fun q hq ↦ (hσ' q (Ico_subset_Icc_self hq)).hasDerivWithinAt)
          (fun _ hq ↦ (hmem (Ico_subset_Icc_self hq)).2) he (right_mem_Icc.mpr hrt)
      · rw [uIcc_of_ge htr] at hγ' hσ' hmem
        exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ v) (s := fun _ ↦ W)
          (fun _ _ ↦ hLip) (HasDerivAt.continuousOn hγ')
          (fun q hq ↦ (hγ' q (Ioc_subset_Icc_self hq)).hasDerivWithinAt)
          (fun _ hq ↦ (hmem (Ioc_subset_Icc_self hq)).1) (HasDerivAt.continuousOn hσ')
          (fun q hq ↦ (hσ' q (Ioc_subset_Icc_self hq)).hasDerivWithinAt)
          (fun _ hq ↦ (hmem (Ioc_subset_Icc_self hq)).2) he (left_mem_Icc.mpr htr)
    · filter_upwards [((hc.ne_iff_eventually_ne hd).mp he).filter_mono nhdsWithin_le_nhds]
        with t ht
      exact iff_of_false he ht
  have hiff := isPreconnected_uIcc.induction₂ (fun r t ↦ γ r = σ r ↔ γ t = σ t)
    hlocal (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm)
    left_mem_uIcc right_mem_uIcc
  exact hiff.mp (hγ.1.trans hσ.1.symm)

/-- The endpoint is chosen independently of any particular analytic tube. -/
private def motion (v : LiftedState → LiftedState) (z : LiftedState × ℝ) : LiftedState :=
  Classical.epsilon (IsTrajectory v z.1 z.2) z.2

private theorem motion_eq {v : LiftedState → LiftedState} {y : LiftedState} {s : ℝ}
    {γ : ℝ → LiftedState} (hγ : IsTrajectory v y s γ) : motion v (y, s) = γ s :=
  trajectory_unique (Classical.epsilon_spec ⟨γ, hγ⟩) hγ

/-- Analyticity and the differential equation pass to the chosen motion on
the whole open tube, including the part before the initial time. -/
private theorem motion_on_tube (h : AutonomousTube) {v : LiftedState → LiftedState}
    {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → LiftedState}
    (hγ : ∀ t ∈ Icc 0 T, AnalyticAt ℝ v (γ t) ∧ HasDerivAt γ (v (γ t)) t) :
    ∃ (V : Set LiftedState) (I : Set ℝ),
      IsOpen V ∧ γ 0 ∈ V ∧ IsOpen I ∧ IsPreconnected I ∧ Icc 0 T ⊆ I ∧
      AnalyticOnNhd ℝ (motion v) (V ×ˢ I) ∧
      EqOn (fun t ↦ motion v (γ 0, t)) γ (Icc 0 T) ∧
      ∀ y ∈ V, motion v (y, 0) = y ∧ ∀ s ∈ I,
        HasDerivAt (fun r ↦ motion v (y, r)) (v (motion v (y, s))) s := by
  obtain ⟨V, ε, hε, Φ, hV, hV₀, _, ha, hinit, heq, hode, _⟩ :=
    h (isOpen_analyticAt ℝ v) (v := v) (fun _ hx ↦ hx) hT (γ := γ)
      (HasDerivAt.continuousOn fun t ht ↦ (hγ t ht).2) (fun t ht ↦ (hγ t ht).1)
      (fun t ht ↦ (hγ t ht).2.hasDerivWithinAt)
  let I := Ioo (-ε) (T + ε)
  have hI : IsOpen I := isOpen_Ioo
  have hsub : Icc 0 T ⊆ I :=
    Icc_subset_Ioo (neg_lt_zero.mpr hε) (lt_add_of_pos_right T hε)
  have hzero : (0 : ℝ) ∈ I := hsub (left_mem_Icc.mpr hT)
  have hagree : EqOn (motion v) Φ (V ×ˢ I) := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    exact motion_eq (γ := fun r ↦ Φ (y, r))
      ⟨hinit y hy, fun r hr ↦ hode y hy r (ordConnected_Ioo.uIcc_subset hzero hs hr)⟩
  refine ⟨V, I, hV, hV₀, hI, isPreconnected_Ioo, hsub,
    ha.congr (hV.prod hI) hagree.symm, ?_, ?_⟩
  · intro t ht
    exact (hagree (x := (γ 0, t)) ⟨hV₀, hsub ht⟩).trans (heq ht)
  · intro y hy
    have he : ∀ s ∈ I, motion v (y, s) = Φ (y, s) := fun _ hs ↦ hagree ⟨hy, hs⟩
    refine ⟨(he 0 hzero).trans (hinit y hy), fun s hs ↦ ?_⟩
    rw [he s hs]
    exact (hode y hy s hs).2.congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hs) he)

/-- The two parameters are fixed, while the clock advances at unit speed. -/
private def liftedField (f : TwoParameters) (z : LiftedState) : LiftedState :=
  ![0, 0, 1, f (z 0, z 1) (z 2) (z 3)]

private theorem analytic_coordinate (i : Fin 4) (z : LiftedState) :
    AnalyticAt ℝ (fun w : LiftedState ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt z

private theorem analytic_liftedField {f : TwoParameters} {z : LiftedState}
    (hf : AnalyticAt ℝ (jointField f) ((z 0, z 1), z 2, z 3)) :
    AnalyticAt ℝ (liftedField f) z := by
  have hp := fun i ↦ analytic_coordinate i z
  apply AnalyticAt.pi (f := fun i w ↦ liftedField f w i)
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hf.comp_of_eq (((hp 0).prod (hp 1)).prod ((hp 2).prod (hp 3))) rfl

private def initialState (a : ℝ) (y : Plane × ℝ) : LiftedState :=
  ![y.1.1, y.1.2, a, y.2]

private theorem analytic_initialState (a : ℝ) (y : Plane × ℝ) :
    AnalyticAt ℝ (initialState a) y := by
  apply AnalyticAt.pi (f := fun i w ↦ initialState a w i)
  intro i
  fin_cases i
  · exact analyticAt_fst.comp analyticAt_fst
  · exact analyticAt_snd.comp analyticAt_fst
  · exact analyticAt_const
  · exact analyticAt_snd

/-- The scalar solution lifted to elapsed time. -/
private def liftedCurve (a : ℝ) (u : ℝ → ℝ) (s : ℝ) : LiftedState :=
  ![0, 0, a + s, u (a + s)]

private theorem liftedCurve_solves {f : TwoParameters} {a b : ℝ} {u : ℝ → ℝ}
    (hu : Solves (f 0) a b u)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℝ (jointField f) (0, t, u t))
    (s : ℝ) (hs : s ∈ Icc 0 (b - a)) :
    AnalyticAt ℝ (liftedField f) (liftedCurve a u s) ∧
    HasDerivAt (liftedCurve a u) (liftedField f (liftedCurve a u s)) s := by
  have ht : a + s ∈ Icc a b := ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
  refine ⟨analytic_liftedField (hf _ ht), hasDerivAt_pi.mpr ?_⟩
  intro i
  have htime : HasDerivAt (fun r : ℝ ↦ a + r) 1 s := (hasDerivAt_id' s).const_add a
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact htime
  · exact ((hu _ ht).comp s htime).congr_deriv (mul_one _)

/-- Recover the parameter and clock coordinates by comparison with functions
having the same constant derivatives on the open time interval. -/
private theorem projected_deriv {f : TwoParameters} {a : ℝ} {y : Plane × ℝ}
    {γ : ℝ → LiftedState} {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I)
    (hzero : (0 : ℝ) ∈ I) (hinit : γ 0 = initialState a y)
    (hγ : ∀ r ∈ I, HasDerivAt γ (liftedField f (γ r)) r) (s : ℝ) (hs : s ∈ I) :
    HasDerivAt (fun r ↦ γ r 3) (f y.1 (a + s) (γ s 3)) s := by
  have coord (i : Fin 4) (g : ℝ → ℝ) (hg₀ : g 0 = initialState a y i)
      (hg : ∀ r ∈ I, HasDerivAt g (liftedField f (γ r) i) r) :
      γ s i = g s := by
    have hd := fun r (hr : r ∈ I) ↦ hasDerivAt_pi.mp (hγ r hr) i
    exact hI.eqOn_of_deriv_eq hc (f := fun r ↦ γ r i) (g := g)
      (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hg r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hd r hr).deriv.trans (hg r hr).deriv.symm)
      hzero (by rw [hinit, hg₀]) hs
  have hp : γ s 0 = y.1.1 :=
    coord 0 (fun _ ↦ y.1.1) rfl (fun _ _ ↦ hasDerivAt_const _ _)
  have hq : γ s 1 = y.1.2 :=
    coord 1 (fun _ ↦ y.1.2) rfl (fun _ _ ↦ hasDerivAt_const _ _)
  have ht : γ s 2 = a + s :=
    coord 2 (fun r ↦ a + r) (add_zero a) (fun r _ ↦ (hasDerivAt_id' r).const_add a)
  refine (hasDerivAt_pi.mp (hγ s hs) 3).congr_deriv ?_
  change f (γ s 0, γ s 1) (γ s 2) (γ s 3) = _
  rw [hp, hq, ht]

/-- Read the last component at elapsed time, with the initial clock set to a. -/
private def scalarPath (f : TwoParameters) (a : ℝ) : FamilyPath :=
  fun p x t ↦ motion (liftedField f) (initialState a (p, x), t - a) 3

private theorem scalarPath_analytic {f : TwoParameters} {a t : ℝ} {y : Plane × ℝ}
    (ha : AnalyticAt ℝ (motion (liftedField f)) (initialState a y, t - a)) :
    AnalyticAt ℝ (jointPath (scalarPath f a)) (y, t) := by
  have hinput : AnalyticAt ℝ
      (fun z : (Plane × ℝ) × ℝ ↦ (initialState a z.1, z.2 - a)) (y, t) :=
    ((analytic_initialState a y).comp_of_eq analyticAt_fst rfl).prod
      (analyticAt_snd.sub analyticAt_const)
  exact (analytic_coordinate 3 _).comp (ha.comp_of_eq hinput rfl)

private theorem scalarPath_solves {f : TwoParameters} {a b : ℝ} {y : Plane × ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) (hzero : (0 : ℝ) ∈ I)
    (hsub : Icc 0 (b - a) ⊆ I)
    (hinit : motion (liftedField f) (initialState a y, 0) = initialState a y)
    (hode : ∀ s ∈ I, HasDerivAt (fun r ↦ motion (liftedField f) (initialState a y, r))
        (liftedField f (motion (liftedField f) (initialState a y, s))) s) :
    scalarPath f a y.1 y.2 a = y.2 ∧ Solves (f y.1) a b (scalarPath f a y.1 y.2) := by
  constructor
  · unfold scalarPath
    rw [sub_self, Prod.mk.eta, hinit]
    rfl
  · intro t ht
    have hs := hsub (show t - a ∈ Icc 0 (b - a) from
      ⟨sub_nonneg.mpr ht.1, sub_le_sub ht.2 le_rfl⟩)
    have hd := projected_deriv (γ := fun r ↦ motion (liftedField f) (initialState a y, r))
      hI hc hzero hinit hode (t - a) hs
    rw [add_sub_cancel] at hd
    exact (hd.comp t ((hasDerivAt_id' t).sub_const a)).congr_deriv (mul_one _)

/-- Analytic autonomous tubes yield a single scalar solution family for all
analytic reference solutions on the prescribed time interval. -/
theorem scalar_analytic (h : AutonomousTube) : AnalyticODE := by
  intro f a b hab
  refine ⟨scalarPath f a, ?_⟩
  intro u hu hf
  have hT := sub_nonneg.mpr hab.le
  obtain ⟨V, I, hV, hV₀, hI, hc, hsub, ha, heq, hode⟩ :=
    motion_on_tube h hT (liftedCurve_solves hu hf)
  have hinit : liftedCurve a u 0 = initialState a (0, u a) := by
    simp only [liftedCurve, add_zero]
    rfl
  rw [hinit] at hV₀ heq
  have htime (t : ℝ) (ht : t ∈ Icc a b) : t - a ∈ Icc 0 (b - a) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub ht.2 le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have he := congrFun (heq (htime t ht)) 3
    change scalarPath f a 0 (u a) t = u (a + (t - a)) at he
    rwa [add_sub_cancel] at he
  · intro t ht
    exact scalarPath_analytic (ha _ ⟨hV₀, hsub (htime t ht)⟩)
  · filter_upwards [(analytic_initialState a (0, u a)).continuousAt.eventually
      (hV.mem_nhds hV₀)] with y hy
    obtain ⟨hy₀, hγ⟩ := hode (initialState a y) hy
    exact scalarPath_solves hI hc (hsub (left_mem_Icc.mpr hT)) hsub hy₀ hγ

end Periodic
