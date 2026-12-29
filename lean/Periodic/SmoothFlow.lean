-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.AnalyticODE
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open scoped ContDiff

namespace Center

def AbelTube (A B : ℝ → ℝ) (l r : ℝ) (v : Scalar) : Prop :=
  ∀ x ∈ Icc l r, v x 0 = x ∧ Solves (abel A B) 0 1 (v x) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (Function.uncurry v) (x,t)

def terminal (v : Scalar) (x : ℝ) : ℝ := v x 1

theorem AbelTube.smooth {A B : ℝ → ℝ} {l r : ℝ} {v : Scalar} (ht : AbelTube A B l r v)
    {x : ℝ} (hx : x ∈ Icc l r) : ContDiffAt ℝ 2 (terminal v) x :=
  ((ht x hx).2.2 1 (right_mem_Icc.mpr zero_le_one)).comp
    (f := fun y => (y,(1:ℝ))) x (by fun_prop)

theorem poly_smooth {d : ℕ} {A : ℝ → ℝ} (h : Poly d A) (n : ℕ∞ω) :
    ContDiff ℝ n A := by
  obtain ⟨p,_,he⟩ := h
  rw [show A = fun x => p.eval x from funext he]
  exact p.contDiff_aeval n

theorem make_tube (flow : AnalyticODE) {d : ℕ} {A B : ℝ → ℝ}
    (ha : Poly d A) (hb : Poly d B) {l r : ℝ}
    (hu : ∀ x ∈ Icc l r, ∃ u : ℝ → ℝ, Solves (abel A B) 0 1 u ∧ u 0 = x) :
    ∃ v, AbelTube A B l r v := by
  let f : TwoParameters := fun _ => abel A B
  obtain ⟨U,hU⟩ := flow f 0 1 zero_lt_one
  have hA := poly_smooth ha ω
  have hB := poly_smooth hb ω
  have hs : ContDiff ℝ ω (jointField f) := by
    unfold jointField f abel
    fun_prop
  refine ⟨U 0, fun x hx => ?_⟩
  obtain ⟨u,hsol,rfl⟩ := hu x hx
  obtain ⟨_,hsm,hnear⟩ := hU u hsol (fun _ _ => hs.contDiffAt.analyticAt)
  refine ⟨hnear.self_of_nhds.1,hnear.self_of_nhds.2, fun t ht => ?_⟩
  exact (hsm t ht).contDiffAt.comp (f := fun z : Plane => (((0:Plane),z.1), z.2)) (u 0,t) (by fun_prop)

theorem fixed_in_tube {d : ℕ} {A B : ℝ → ℝ} (ha : Poly d A) (hb : Poly d B)
    {l r : ℝ} {v : Scalar} (ht : AbelTube A B l r v) {x : ℝ} (hx : x ∈ Ioo l r)
    (hs : Simple (abel A B) 1 x) :
    terminal v x = x ∧ deriv (terminal v) x ≠ 1 := by
  obtain ⟨_,R,hxR,hR,m,hm,hne⟩ := hs
  have eq : terminal v =ᶠ[𝓝 x] R := by
    filter_upwards [hR, Ioo_mem_nhds hx.1 hx.2] with y hy hiy
    obtain ⟨h₀,hsol,_⟩ := ht y (Ioo_subset_Icc_self hiy)
    exact abel_ends_unique (poly_smooth ha 2).continuous (poly_smooth hb 2).continuous
      zero_le_one ⟨_,hsol,h₀,rfl⟩ hy
  exact ⟨eq.self_of_nhds.trans hxR, by rwa [eq.deriv_eq,hm.deriv]⟩

end Center

end Periodic
