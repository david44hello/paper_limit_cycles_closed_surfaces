-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Polar
public import Periodic.SmoothFlow
public import Periodic.SmoothIntegral
public import Periodic.CenterCounts
public import Periodic.Flow
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open scoped ContDiff
namespace Center
open Polar

variable {d : ℕ} {A B : ℝ → ℝ} {v : Scalar} {l r : ℝ}

def angularField (d : ℕ) (A B : ℝ → ℝ) : TwoParameters :=
  fun p => G d A B p.1 p.2

def polarTime (d : ℕ) (A B : ℝ → ℝ) (κ ρ τ : ℝ) (U : FamilyPath)
    (p : Plane) (x : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..turn, (rate d A B κ p.1 p.2 ρ τ θ (U p x θ))⁻¹

def admissible (d : ℕ) (A B : ℝ → ℝ) (p : Plane) (x : ℝ) (U : FamilyPath) : Prop :=
  U p x 0 = x ∧ Solves (G d A B p.1 p.2) 0 turn (U p x) ∧
    ∀ θ ∈ Icc 0 turn, 0 < 1 + p.2 * U p x θ ∧ 0 < W d A B p.1 p.2 θ (U p x θ)

theorem smooth_angular (hA : Poly d A) (hB : Poly d B) (θ u : ℝ) :
    AnalyticAt ℝ (jointField (angularField d A B)) (0,θ,u) := by
  apply ContDiffAt.analyticAt
  exact (G_contDiffAt (δ := 0) (ε := 0) (θ := θ) (u := u) hA hB ω (by simp)
    (by simp)).comp (f := fun z : Plane × Plane => (z.1.1,z.1.2,z.2)) (0,θ,u) (by fun_prop)

theorem tube (smooth : AnalyticODE) (hA : Poly d A) (hB : Poly d B)
    (hv : AbelTube A B l r v) :
    ∃ U : FamilyPath, ∀ x ∈ Icc l r,
      EqOn (U 0 x) (U0 (v x)) (Icc 0 turn) ∧
      (∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (jointPath U) ((0,x),θ)) ∧
      ∀ᶠ z : Plane × ℝ in 𝓝 (0,x), admissible d A B z.1 z.2 U := by
  obtain ⟨U,hU⟩ := smooth (angularField d A B) 0 turn turn_pos
  refine ⟨U, fun x hx => ?_⟩
  obtain ⟨h0,hsol,_⟩ := hv x hx
  have hh := hU (U0 (v x)) (solves_U0 d hsol) (fun θ _ => smooth_angular hA hB θ _)
  rw [U0_zero, h0] at hh
  obtain ⟨he,ha,hnear⟩ := hh
  have hd : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (jointPath U) (((0:Plane),x),θ) :=
    fun θ hθ => (ha θ hθ).contDiffAt
  refine ⟨he,hd,?_⟩
  have pos : ∀ᶠ z : Plane × ℝ in 𝓝 (0,x), ∀ θ ∈ Icc 0 turn,
      0 < 1+z.1.2*U z.1 z.2 θ ∧ 0 < W d A B z.1.1 z.1.2 θ (U z.1 z.2 θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    let p : (Plane × ℝ) × ℝ := ((0,x),θ)
    have hc : ContinuousAt (fun z => 1+z.1.1.2*jointPath U z) p :=
      continuousAt_const.add (continuousAt_fst.fst.snd.mul (hd θ hθ).continuousAt)
    have hw : ContinuousAt (fun z : (Plane × ℝ) × ℝ =>
        W d A B z.1.1.1 z.1.1.2 z.2 (jointPath U z)) p :=
      (W_comp_contDiffAt hA hB contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd contDiffAt_snd
        (hd θ hθ) (by simp)).continuousAt
    exact (hc.eventually (lt_mem_nhds (by simp [p]))).and
      (hw.eventually (lt_mem_nhds (by simp [p])))
  filter_upwards [hnear,pos] with z hsol' hz
  exact ⟨hsol'.1,hsol'.2,hz⟩

theorem time_smooth (hA : Poly d A) (hB : Poly d B) (κ τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {U : FamilyPath} {x : ℝ} (hd : ∀ θ ∈ Icc 0 turn, ContDiffAt ℝ 2 (jointPath U) ((0,x),θ)) :
    ContDiffAt ℝ 2 (Function.uncurry (polarTime d A B κ ρ τ U)) (0,x) := by
  let F := fun z : Plane × ℝ => fun θ => (rate d A B κ z.1.1 z.1.2 ρ τ θ (U z.1 z.2 θ))⁻¹
  change ContDiffAt ℝ 2 (fun z => ∫ θ in (0:ℝ)..turn, F z θ) (0,x)
  apply smooth_integral turn_pos.le
  intro θ hθ
  have hw : 0 < W d A B 0 0 θ (U 0 x θ) := by simp
  have hk : ContDiffAt ℝ 2 (fun z : (Plane × ℝ) × ℝ =>
      rate d A B κ z.1.1.1 z.1.1.2 ρ τ z.2 (jointPath U z)) ((0,x),θ) :=
    rate_comp_contDiffAt hA hB contDiffAt_const contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd
      contDiffAt_const contDiffAt_const contDiffAt_snd (hd θ hθ) (by simp)
  exact hk.inv (rate_pos κ τ hρ hw).ne'

/-- At fixed positive clock parameters there is no singularity in this limit. -/
theorem small_params (smooth : AnalyticODE) (hA : Poly d A) (hB : Poly d B)
    (hv : AbelTube A B l r v) (κ τ : ℝ) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ (U : FamilyPath) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      CenterAtZero (field d A B κ δ ε ρ τ) ∧
      (∀ x ∈ Icc l r, EqOn (U 0 x) (U0 (v x)) (Icc 0 turn) ∧
        ContDiffAt ℝ 2 (polarTime d A B κ ρ τ U 0) x) ∧
      (∀ x ∈ Icc l r, admissible d A B (δ,ε) x U ∧
        ContDiffAt ℝ 2 (polarTime d A B κ ρ τ U (δ,ε)) x) ∧
      C2Close l r η (Scaled ρ κ (polarTime d A B κ ρ τ U (δ,ε)))
        (Scaled ρ κ (polarTime d A B κ ρ τ U 0)) := by
  obtain ⟨U,hu⟩ := tube smooth hA hB hv
  let T := polarTime d A B κ ρ τ U
  have hs (x) (hx : x ∈ Icc l r) : ContDiffAt ℝ 2 (Function.uncurry T) (0,x) :=
    time_smooth hA hB κ τ hρ (hu x hx).2.1
  have hsm (x) (hx : x ∈ Icc l r) :
      ContDiffAt ℝ 2 (Function.uncurry (fun p => Scaled ρ κ (T p))) (0,x) :=
    (((contDiffAt_const.mul (hs x hx)).div_const π).sub contDiffAt_const).div_const κ
  have hclose := uniform_C2_of_contDiffAt_plane isCompact_Icc hsm η hη
  have hok : ∀ᶠ p : Plane in 𝓝 0, ∀ x ∈ Icc l r,
      admissible d A B p x U ∧ ContDiffAt ℝ 2 (T p) x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    filter_upwards [(hu x hx).2.2, (hs x hx).eventually (by simp)] with z hz htz
    exact ⟨hz,htz.comp (f := fun y => (z.1,y)) z.2 (by fun_prop)⟩
  obtain ⟨s,hs₀,t,ht₀,hst⟩ := mem_nhds_prod_iff.mp (show _ ∈ 𝓝 (((0:ℝ),0) : Plane) from
    hok.and hclose)
  obtain ⟨δ,hδs,hδ⟩ := ((eventually_mem_set.mpr hs₀).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨e,he,hcenter⟩ := global_center hA hB hδ
  obtain ⟨ε,hεt,hε,heε⟩ := ((eventually_mem_set.mpr ht₀).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT he))).exists
  obtain ⟨hpts,hb⟩ := hst (show (δ,ε) ∈ s ×ˢ t from ⟨hδs,hεt⟩)
  exact ⟨U,δ,ε,hδ,hε,hcenter ε (by rw [abs_of_pos hε]; exact heε.le) κ ρ τ hρ,
    fun x hx => ⟨(hu x hx).1, (hs x hx).comp (f := fun y => ((0:Plane),y)) x
      (by fun_prop)⟩,hpts,hb⟩
end Center

end Periodic
