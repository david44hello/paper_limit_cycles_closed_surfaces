-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Diffeomorphism invariance and the positive `ℝP²` direction (§2)

This module proves:
1. Reflexivity, symmetry, and transitivity of `RealAnalyticDiffeo`, and pushforward of
   `AnalyticVectorField`, `AnalyticVectorFieldFamily`, integral curves, periodic orbits,
   isolated periodic orbits, transverse first-return maps, hyperbolic periodic orbits,
   separating periodic orbits, and `HasUniformFiniteness`.
2. `theorem_sec2_rp2_uniform_finiteness_proof`: lifting any jointly real analytic family on
   `ℝP²` through the 2-sheeted real analytic covering `S² → ℝP²` transfers Corollary 1.1
   (`SphereGlobalFiniteness S2`) to `HasUniformFiniteness RP2`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. Basic properties of `RealAnalyticManifold` charts and `RealAnalyticDiffeo` -/

lemma RealAnalyticManifold.exists_chart {d : ℕ} (M : RealAnalyticManifold d) (x : M.carrier) :
    ∃ i : M.idx, x ∈ M.dom i := by
  have hx : x ∈ (⋃ i, M.dom i) := by rw [M.cover]; exact Set.mem_univ x
  exact Set.mem_iUnion.mp hx

lemma RealAnalyticManifold.transDom_open {d : ℕ} (M : RealAnalyticManifold d) (i j : M.idx) :
    IsOpen (M.transDom i j) := by
  unfold RealAnalyticManifold.transDom
  exact (M.invFun_cont i).isOpen_inter_preimage (M.target_open i) (M.dom_open j)

lemma RealAnalyticManifold.trans_mem_target {d : ℕ} (M : RealAnalyticManifold d)
    {i j : M.idx} {x : Fin d → ℝ} (hx : x ∈ M.transDom i j) :
    M.trans i j x ∈ M.target j :=
  M.mapsTo_toFun j hx.2

lemma RealAnalyticManifold.trans_mem_transDom {d : ℕ} (M : RealAnalyticManifold d)
    {i j : M.idx} {x : Fin d → ℝ} (hx : x ∈ M.transDom i j) :
    M.trans i j x ∈ M.transDom j i := by
  refine ⟨M.mapsTo_toFun j hx.2, ?_⟩
  change M.invFun j (M.toFun j (M.invFun i x)) ∈ M.dom i
  rw [M.left_inv j hx.2]
  exact M.mapsTo_invFun i hx.1

lemma RealAnalyticManifold.trans_trans {d : ℕ} (M : RealAnalyticManifold d)
    {i j k : M.idx} {x : Fin d → ℝ}
    (hxij : x ∈ M.transDom i j) :
    M.trans j k (M.trans i j x) = M.trans i k x := by
  unfold RealAnalyticManifold.trans
  rw [M.left_inv j hxij.2]

lemma RealAnalyticManifold.trans_self {d : ℕ} (M : RealAnalyticManifold d)
    {i : M.idx} {x : Fin d → ℝ} (hx : x ∈ M.target i) :
    M.trans i i x = x := by
  unfold RealAnalyticManifold.trans
  exact M.right_inv i hx

lemma RealAnalyticManifold.fderiv_trans_comp {d : ℕ} (M : RealAnalyticManifold d)
    {i j k : M.idx} {x : Fin d → ℝ}
    (hxij : x ∈ M.transDom i j) (hxik : x ∈ M.transDom i k) :
    (fderiv ℝ (M.trans j k) (M.trans i j x)).comp (fderiv ℝ (M.trans i j) x) =
      fderiv ℝ (M.trans i k) x := by
  have h1 : DifferentiableAt ℝ (M.trans i j) x :=
    (M.trans_analytic i j x hxij).differentiableAt
  have h2 : DifferentiableAt ℝ (M.trans j k) (M.trans i j x) := by
    refine (M.trans_analytic j k (M.trans i j x) ?_).differentiableAt
    refine ⟨M.mapsTo_toFun j hxij.2, ?_⟩
    change M.invFun j (M.toFun j (M.invFun i x)) ∈ M.dom k
    rw [M.left_inv j hxij.2]
    exact hxik.2
  have hcomp : HasFDerivAt (fun y => M.trans j k (M.trans i j y))
      ((fderiv ℝ (M.trans j k) (M.trans i j x)).comp (fderiv ℝ (M.trans i j) x)) x :=
    h2.hasFDerivAt.comp x h1.hasFDerivAt
  have heq : (fun y => M.trans j k (M.trans i j y)) =ᶠ[𝓝 x] M.trans i k := by
    filter_upwards [(M.transDom_open i j).mem_nhds hxij] with y hy
    exact M.trans_trans hy
  exact (hcomp.congr_of_eventuallyEq heq.symm).fderiv.symm

lemma RealAnalyticManifold.fderiv_trans_inv {d : ℕ} (M : RealAnalyticManifold d)
    {i j : M.idx} {x : Fin d → ℝ} (hx : x ∈ M.transDom i j) :
    (fderiv ℝ (M.trans j i) (M.trans i j x)).comp (fderiv ℝ (M.trans i j) x) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have h := M.fderiv_trans_comp hx ⟨hx.1, M.mapsTo_invFun i hx.1⟩
  rw [h]
  have heq : M.trans i i =ᶠ[𝓝 x] id := by
    filter_upwards [(M.target_open i).mem_nhds hx.1] with y hy
    exact M.trans_self hy
  exact (hasFDerivAt_id x |>.congr_of_eventuallyEq heq).fderiv

/-- Identity real analytic diffeomorphism. -/
def RealAnalyticDiffeo.refl {d : ℕ} (M : RealAnalyticManifold d) :
    RealAnalyticDiffeo M M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id
  toFun_analytic i j := M.trans_analytic i j
  invFun_analytic j i := M.trans_analytic j i

/-- Inverse of a real analytic diffeomorphism. -/
def RealAnalyticDiffeo.symm {d : ℕ} {M₁ M₂ : RealAnalyticManifold d}
    (e : RealAnalyticDiffeo M₁ M₂) : RealAnalyticDiffeo M₂ M₁ where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun
  toFun_analytic := e.invFun_analytic
  invFun_analytic := e.toFun_analytic

/-- Chart-level forward map of a real analytic diffeomorphism `e`. -/
def RealAnalyticDiffeo.chartFun {d : ℕ} {M₁ M₂ : RealAnalyticManifold d}
    (e : RealAnalyticDiffeo M₁ M₂) (i : M₁.idx) (j : M₂.idx) (x : Fin d → ℝ) : Fin d → ℝ :=
  M₂.toFun j (e.toFun (M₁.invFun i x))

/-- Domain of `e.chartFun i j`. -/
def RealAnalyticDiffeo.chartDom {d : ℕ} {M₁ M₂ : RealAnalyticManifold d}
    (e : RealAnalyticDiffeo M₁ M₂) (i : M₁.idx) (j : M₂.idx) : Set (Fin d → ℝ) :=
  M₁.target i ∩ (fun x => e.toFun (M₁.invFun i x)) ⁻¹' M₂.dom j

lemma RealAnalyticDiffeo.chartDom_open {d : ℕ} {M₁ M₂ : RealAnalyticManifold d}
    (e : RealAnalyticDiffeo M₁ M₂) (i : M₁.idx) (j : M₂.idx) :
    IsOpen (e.chartDom i j) := by
  unfold RealAnalyticDiffeo.chartDom
  exact (e.continuous_toFun.comp_continuousOn (M₁.invFun_cont i)).isOpen_inter_preimage
    (M₁.target_open i) (M₂.dom_open j)

/-- Convert a real analytic diffeomorphism to a homeomorphism. -/
def RealAnalyticDiffeo.toHomeomorph {d : ℕ} {M₁ M₂ : RealAnalyticManifold d}
    (e : RealAnalyticDiffeo M₁ M₂) : M₁.carrier ≃ₜ M₂.carrier where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

/-- Composition of real analytic diffeomorphisms. -/
def RealAnalyticDiffeo.trans {d : ℕ} {M₁ M₂ M₃ : RealAnalyticManifold d}
    (e₁ : RealAnalyticDiffeo M₁ M₂) (e₂ : RealAnalyticDiffeo M₂ M₃) :
    RealAnalyticDiffeo M₁ M₃ where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  left_inv x := by change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun x))) = x; rw [e₂.left_inv, e₁.left_inv]
  right_inv x := by change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun x))) = x; rw [e₁.right_inv, e₂.right_inv]
  continuous_toFun := e₂.continuous_toFun.comp e₁.continuous_toFun
  continuous_invFun := e₁.continuous_invFun.comp e₂.continuous_invFun
  toFun_analytic i k := by
    intro x hx
    obtain ⟨j, hj⟩ := M₂.exists_chart (e₁.toFun (M₁.invFun i x))
    have hx1 : x ∈ e₁.chartDom i j := ⟨hx.1, hj⟩
    have hy : e₁.chartFun i j x ∈ e₂.chartDom j k := by
      refine ⟨M₂.mapsTo_toFun j hj, ?_⟩
      change e₂.toFun (M₂.invFun j (M₂.toFun j (e₁.toFun (M₁.invFun i x)))) ∈ M₃.dom k
      rw [M₂.left_inv j hj]
      exact hx.2
    have hcomp : AnalyticAt ℝ (fun u => e₂.chartFun j k (e₁.chartFun i j u)) x :=
      (e₂.toFun_analytic j k _ hy).comp (e₁.toFun_analytic i j _ hx1)
    refine hcomp.congr ?_
    filter_upwards [(e₁.chartDom_open i j).mem_nhds hx1] with u hu
    simp only [RealAnalyticDiffeo.chartFun, Function.comp_apply]
    rw [M₂.left_inv j hu.2]
  invFun_analytic k i := by
    intro z hz
    obtain ⟨j, hj⟩ := M₂.exists_chart (e₂.invFun (M₃.invFun k z))
    have hz1 : z ∈ e₂.symm.chartDom k j := ⟨hz.1, hj⟩
    have hy : e₂.symm.chartFun k j z ∈ e₁.symm.chartDom j i := by
      refine ⟨M₂.mapsTo_toFun j hj, ?_⟩
      change e₁.invFun (M₂.invFun j (M₂.toFun j (e₂.invFun (M₃.invFun k z)))) ∈ M₁.dom i
      rw [M₂.left_inv j hj]
      exact hz.2
    have hcomp : AnalyticAt ℝ (fun u => e₁.symm.chartFun j i (e₂.symm.chartFun k j u)) z :=
      (e₁.invFun_analytic j i _ hy).comp (e₂.invFun_analytic k j _ hz1)
    refine hcomp.congr ?_
    filter_upwards [(e₂.symm.chartDom_open k j).mem_nhds hz1] with u hu
    simp only [RealAnalyticDiffeo.chartFun, RealAnalyticDiffeo.symm, Function.comp_apply]
    have hu2 : e₂.invFun (M₃.invFun k u) ∈ M₂.dom j := hu.2
    rw [M₂.left_inv j hu2]

/-- Pushforward of an analytic vector field along a real analytic diffeomorphism `e : S₁ ≃ S₂`. -/
noncomputable def AnalyticVectorField.pushforward {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (X : AnalyticVectorField S₁) : AnalyticVectorField S₂ :=
  let evalChart (j : S₂.idx) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
    letI := Classical.propDecidable
    if hy : y ∈ S₂.target j then
      let i : S₁.idx := Classical.choose (S₁.exists_chart (e.invFun (S₂.invFun j y)))
      fderiv ℝ (e.chartFun i j) (S₁.toFun i (e.invFun (S₂.invFun j y)))
        (X.localVec i (S₁.toFun i (e.invFun (S₂.invFun j y))))
    else 0
  have heq_chart : ∀ (j : S₂.idx) (i : S₁.idx) (y : Fin 2 → ℝ),
      y ∈ S₂.target j → e.invFun (S₂.invFun j y) ∈ S₁.dom i →
      evalChart j y =
        fderiv ℝ (e.chartFun i j) (S₁.toFun i (e.invFun (S₂.invFun j y)))
          (X.localVec i (S₁.toFun i (e.invFun (S₂.invFun j y)))) := by
    intro j i y hy hi
    dsimp only [evalChart]
    rw [dite_eq_left_iff.mpr (fun h => absurd hy h)]
    set i₀ : S₁.idx := Classical.choose (S₁.exists_chart (e.invFun (S₂.invFun j y)))
    have hi₀ : e.invFun (S₂.invFun j y) ∈ S₁.dom i₀ :=
      Classical.choose_spec (S₁.exists_chart (e.invFun (S₂.invFun j y)))
    set x := S₁.toFun i (e.invFun (S₂.invFun j y))
    set x₀ := S₁.toFun i₀ (e.invFun (S₂.invFun j y))
    have hx_dom : x ∈ S₁.transDom i i₀ := by
      refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
      change S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j y))) ∈ S₁.dom i₀
      rw [S₁.left_inv i hi]; exact hi₀
    have hx₀_eq : x₀ = S₁.trans i i₀ x := by
      unfold RealAnalyticManifold.trans
      rw [S₁.left_inv i hi]
    have hx₀_chart : x₀ ∈ e.chartDom i₀ j := by
      refine ⟨S₁.mapsTo_toFun i₀ hi₀, ?_⟩
      change e.toFun (S₁.invFun i₀ (S₁.toFun i₀ (e.invFun (S₂.invFun j y)))) ∈ S₂.dom j
      rw [S₁.left_inv i₀ hi₀, e.right_inv]
      exact S₂.mapsTo_invFun j hy
    have hcomp : HasFDerivAt (fun u => e.chartFun i₀ j (S₁.trans i i₀ u))
        ((fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x)) x := by
      have h1 : DifferentiableAt ℝ (S₁.trans i i₀) x :=
        (S₁.trans_analytic i i₀ x hx_dom).differentiableAt
      have h2 : DifferentiableAt ℝ (e.chartFun i₀ j) (S₁.trans i i₀ x) := by
        rw [← hx₀_eq]; exact (e.toFun_analytic i₀ j x₀ hx₀_chart).differentiableAt
      have hc := h2.hasFDerivAt.comp x h1.hasFDerivAt
      rwa [← hx₀_eq] at hc
    have hev : (fun u => e.chartFun i₀ j (S₁.trans i i₀ u)) =ᶠ[𝓝 x] e.chartFun i j := by
      filter_upwards [(S₁.transDom_open i i₀).mem_nhds hx_dom] with u hu
      simp only [RealAnalyticDiffeo.chartFun, RealAnalyticManifold.trans]
      rw [S₁.left_inv i₀ hu.2]
    have hfderiv : (fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x) =
        fderiv ℝ (e.chartFun i j) x :=
      (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
    rw [hx₀_eq, X.compat i i₀ x hx_dom, ← ContinuousLinearMap.comp_apply, ← hx₀_eq, hfderiv]
  { localVec := evalChart
    analytic := fun j => by
      intro y hy
      obtain ⟨i, hi⟩ := S₁.exists_chart (e.invFun (S₂.invFun j y))
      have hy_dom : y ∈ e.symm.chartDom j i := ⟨hy, hi⟩
      have h_eq : evalChart j =ᶠ[𝓝 y]
          fun z => fderiv ℝ (e.chartFun i j) (e.symm.chartFun j i z)
            (X.localVec i (e.symm.chartFun j i z)) := by
        filter_upwards [(e.symm.chartDom_open j i).mem_nhds hy_dom] with z hz
        exact heq_chart j i z hz.1 hz.2
      refine AnalyticAt.congr ?_ h_eq.symm
      set x := e.symm.chartFun j i y
      have hx_chart : x ∈ e.chartDom i j := by
        refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
        change e.toFun (S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j y)))) ∈ S₂.dom j
        rw [S₁.left_inv i hi, e.right_inv]
        exact S₂.mapsTo_invFun j hy
      have h_symm : AnalyticAt ℝ (fun z => e.symm.chartFun j i z) y := e.invFun_analytic j i y hy_dom
      have h_fderiv : AnalyticAt ℝ (fun u => fderiv ℝ (e.chartFun i j) u) x :=
        (e.toFun_analytic i j x hx_chart).fderiv
      have h_vec : AnalyticAt ℝ (X.localVec i) x :=
        X.analytic i x (S₁.mapsTo_toFun i hi)
      have hc1 : AnalyticAt ℝ (fun z => fderiv ℝ (e.chartFun i j) (e.symm.chartFun j i z)) y :=
        AnalyticAt.comp (f := fun z => e.symm.chartFun j i z) (g := fun u => fderiv ℝ (e.chartFun i j) u)
          h_fderiv h_symm
      have hc2 : AnalyticAt ℝ (fun z => X.localVec i (e.symm.chartFun j i z)) y :=
        AnalyticAt.comp (f := fun z => e.symm.chartFun j i z) (g := X.localVec i)
          h_vec h_symm
      exact ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ)).analyticAt_bilinear _).comp (hc2.prod hc1)
    compat := fun j₁ j₂ y hy => by
      have hy1 : y ∈ S₂.target j₁ := hy.1
      have hy2 : S₂.trans j₁ j₂ y ∈ S₂.target j₂ := S₂.trans_mem_target hy
      have hpt : S₂.invFun j₂ (S₂.trans j₁ j₂ y) = S₂.invFun j₁ y := by
        unfold RealAnalyticManifold.trans
        exact S₂.left_inv j₂ hy.2
      obtain ⟨i, hi⟩ := S₁.exists_chart (e.invFun (S₂.invFun j₁ y))
      rw [heq_chart j₁ i y hy1 hi, heq_chart j₂ i (S₂.trans j₁ j₂ y) hy2 (by rwa [hpt]), hpt]
      set x := S₁.toFun i (e.invFun (S₂.invFun j₁ y))
      have hx1 : x ∈ e.chartDom i j₁ := by
        refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
        change e.toFun (S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j₁ y)))) ∈ S₂.dom j₁
        rw [S₁.left_inv i hi, e.right_inv]; exact S₂.mapsTo_invFun j₁ hy1
      have h_val : e.chartFun i j₁ x = y := by
        simp only [RealAnalyticDiffeo.chartFun, x]
        rw [S₁.left_inv i hi, e.right_inv, S₂.right_inv j₁ hy1]
      have hcomp : HasFDerivAt (fun u => S₂.trans j₁ j₂ (e.chartFun i j₁ u))
          ((fderiv ℝ (S₂.trans j₁ j₂) y).comp (fderiv ℝ (e.chartFun i j₁) x)) x := by
        have h1 : DifferentiableAt ℝ (e.chartFun i j₁) x :=
          (e.toFun_analytic i j₁ x hx1).differentiableAt
        have h2 : DifferentiableAt ℝ (S₂.trans j₁ j₂) (e.chartFun i j₁ x) := by
          rw [h_val]; exact (S₂.trans_analytic j₁ j₂ y hy).differentiableAt
        have hc := h2.hasFDerivAt.comp x h1.hasFDerivAt
        rwa [h_val] at hc
      have hev : (fun u => S₂.trans j₁ j₂ (e.chartFun i j₁ u)) =ᶠ[𝓝 x] e.chartFun i j₂ := by
        filter_upwards [(e.chartDom_open i j₁).mem_nhds hx1] with u hu
        simp only [RealAnalyticDiffeo.chartFun, RealAnalyticManifold.trans]
        rw [S₂.left_inv j₁ hu.2]
      have hfderiv : (fderiv ℝ (S₂.trans j₁ j₂) y).comp (fderiv ℝ (e.chartFun i j₁) x) =
          fderiv ℝ (e.chartFun i j₂) x :=
        (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
      rw [← hfderiv, ContinuousLinearMap.comp_apply] }

lemma AnalyticVectorField.pushforward_localVec {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (X : AnalyticVectorField S₁) {i : S₁.idx} {j : S₂.idx} {y : Fin 2 → ℝ}
    (hy : y ∈ S₂.target j) (hi : e.invFun (S₂.invFun j y) ∈ S₁.dom i) :
    (X.pushforward e).localVec j y =
      fderiv ℝ (e.chartFun i j) (S₁.toFun i (e.invFun (S₂.invFun j y)))
        (X.localVec i (S₁.toFun i (e.invFun (S₂.invFun j y)))) := by
  unfold AnalyticVectorField.pushforward
  dsimp only
  rw [dite_eq_left_iff.mpr (fun h => absurd hy h)]
  set i₀ : S₁.idx := Classical.choose (S₁.exists_chart (e.invFun (S₂.invFun j y)))
  have hi₀ : e.invFun (S₂.invFun j y) ∈ S₁.dom i₀ :=
    Classical.choose_spec (S₁.exists_chart (e.invFun (S₂.invFun j y)))
  set x := S₁.toFun i (e.invFun (S₂.invFun j y))
  set x₀ := S₁.toFun i₀ (e.invFun (S₂.invFun j y))
  have hx_dom : x ∈ S₁.transDom i i₀ := by
    refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
    change S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j y))) ∈ S₁.dom i₀
    rw [S₁.left_inv i hi]; exact hi₀
  have hx₀_eq : x₀ = S₁.trans i i₀ x := by
    unfold RealAnalyticManifold.trans; rw [S₁.left_inv i hi]
  have hx₀_chart : x₀ ∈ e.chartDom i₀ j := by
    refine ⟨S₁.mapsTo_toFun i₀ hi₀, ?_⟩
    change e.toFun (S₁.invFun i₀ (S₁.toFun i₀ (e.invFun (S₂.invFun j y)))) ∈ S₂.dom j
    rw [S₁.left_inv i₀ hi₀, e.right_inv]; exact S₂.mapsTo_invFun j hy
  have hcomp : HasFDerivAt (fun u => e.chartFun i₀ j (S₁.trans i i₀ u))
      ((fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x)) x := by
    have h1 := (S₁.trans_analytic i i₀ x hx_dom).differentiableAt
    have h2 : DifferentiableAt ℝ (e.chartFun i₀ j) (S₁.trans i i₀ x) := by
      rw [← hx₀_eq]; exact (e.toFun_analytic i₀ j x₀ hx₀_chart).differentiableAt
    have hc := h2.hasFDerivAt.comp x h1.hasFDerivAt
    rwa [← hx₀_eq] at hc
  have hev : (fun u => e.chartFun i₀ j (S₁.trans i i₀ u)) =ᶠ[𝓝 x] e.chartFun i j := by
    filter_upwards [(S₁.transDom_open i i₀).mem_nhds hx_dom] with u hu
    simp only [RealAnalyticDiffeo.chartFun, RealAnalyticManifold.trans]
    rw [S₁.left_inv i₀ hu.2]
  have hfderiv : (fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x) =
      fderiv ℝ (e.chartFun i j) x :=
    (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
  rw [hx₀_eq, X.compat i i₀ x hx_dom, ← ContinuousLinearMap.comp_apply, ← hx₀_eq, hfderiv]

/-- Pushforward of a jointly real analytic family along a real analytic diffeomorphism `e`. -/
noncomputable def AnalyticVectorFieldFamily.pushforward {m : ℕ} {P : RealAnalyticManifold m}
    {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (F : AnalyticVectorFieldFamily P S₁) : AnalyticVectorFieldFamily P S₂ :=
  let evalChart (α : P.idx) (j : S₂.idx) (ay : (Fin m → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
    letI := Classical.propDecidable
    if hy : ay.2 ∈ S₂.target j then
      let i : S₁.idx := Classical.choose (S₁.exists_chart (e.invFun (S₂.invFun j ay.2)))
      fderiv ℝ (e.chartFun i j) (S₁.toFun i (e.invFun (S₂.invFun j ay.2)))
        (F.localVec α i (ay.1, S₁.toFun i (e.invFun (S₂.invFun j ay.2))))
    else 0
  have heq_chart : ∀ (α : P.idx) (j : S₂.idx) (i : S₁.idx) (a : Fin m → ℝ) (y : Fin 2 → ℝ),
      a ∈ P.target α → y ∈ S₂.target j → e.invFun (S₂.invFun j y) ∈ S₁.dom i →
      evalChart α j (a, y) =
        fderiv ℝ (e.chartFun i j) (S₁.toFun i (e.invFun (S₂.invFun j y)))
          (F.localVec α i (a, S₁.toFun i (e.invFun (S₂.invFun j y)))) := by
    intro α j i a y ha hy hi
    dsimp only [evalChart]
    rw [dite_eq_left_iff.mpr (fun h => absurd hy h)]
    set i₀ : S₁.idx := Classical.choose (S₁.exists_chart (e.invFun (S₂.invFun j y)))
    have hi₀ : e.invFun (S₂.invFun j y) ∈ S₁.dom i₀ :=
      Classical.choose_spec (S₁.exists_chart (e.invFun (S₂.invFun j y)))
    set x := S₁.toFun i (e.invFun (S₂.invFun j y))
    set x₀ := S₁.toFun i₀ (e.invFun (S₂.invFun j y))
    have hx_dom : x ∈ S₁.transDom i i₀ := by
      refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
      change S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j y))) ∈ S₁.dom i₀
      rw [S₁.left_inv i hi]; exact hi₀
    have hx₀_eq : x₀ = S₁.trans i i₀ x := by
      unfold RealAnalyticManifold.trans; rw [S₁.left_inv i hi]
    have hx₀_chart : x₀ ∈ e.chartDom i₀ j := by
      refine ⟨S₁.mapsTo_toFun i₀ hi₀, ?_⟩
      change e.toFun (S₁.invFun i₀ (S₁.toFun i₀ (e.invFun (S₂.invFun j y)))) ∈ S₂.dom j
      rw [S₁.left_inv i₀ hi₀, e.right_inv]; exact S₂.mapsTo_invFun j hy
    have hcomp : HasFDerivAt (fun u => e.chartFun i₀ j (S₁.trans i i₀ u))
        ((fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x)) x := by
      have h1 := (S₁.trans_analytic i i₀ x hx_dom).differentiableAt
      have h2 : DifferentiableAt ℝ (e.chartFun i₀ j) (S₁.trans i i₀ x) := by
        rw [← hx₀_eq]; exact (e.toFun_analytic i₀ j x₀ hx₀_chart).differentiableAt
      have hc := h2.hasFDerivAt.comp x h1.hasFDerivAt
      rwa [← hx₀_eq] at hc
    have hev : (fun u => e.chartFun i₀ j (S₁.trans i i₀ u)) =ᶠ[𝓝 x] e.chartFun i j := by
      filter_upwards [(S₁.transDom_open i i₀).mem_nhds hx_dom] with u hu
      simp only [RealAnalyticDiffeo.chartFun, RealAnalyticManifold.trans]
      rw [S₁.left_inv i₀ hu.2]
    have hfderiv : (fderiv ℝ (e.chartFun i₀ j) x₀).comp (fderiv ℝ (S₁.trans i i₀) x) =
        fderiv ℝ (e.chartFun i j) x :=
      (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
    rw [hx₀_eq, F.surface_compat α i i₀ a x ha hx_dom, ← ContinuousLinearMap.comp_apply,
      ← hx₀_eq, hfderiv]
  { localVec := evalChart
    analytic := fun α j => by
      rintro ⟨a, y⟩ ⟨ha, hy⟩
      obtain ⟨i, hi⟩ := S₁.exists_chart (e.invFun (S₂.invFun j y))
      have hy_dom : y ∈ e.symm.chartDom j i := ⟨hy, hi⟩
      have h_open : IsOpen (P.target α ×ˢ e.symm.chartDom j i) :=
        (P.target_open α).prod (e.symm.chartDom_open j i)
      have h_eq : evalChart α j =ᶠ[𝓝 (a, y)]
          fun p => fderiv ℝ (e.chartFun i j) (e.symm.chartFun j i p.2)
            (F.localVec α i (p.1, e.symm.chartFun j i p.2)) := by
        filter_upwards [h_open.mem_nhds ⟨ha, hy_dom⟩] with p hp
        exact heq_chart α j i p.1 p.2 hp.1 hp.2.1 hp.2.2
      refine AnalyticAt.congr ?_ h_eq.symm
      set x := e.symm.chartFun j i y
      have hx_chart : x ∈ e.chartDom i j := by
        refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
        change e.toFun (S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j y)))) ∈ S₂.dom j
        rw [S₁.left_inv i hi, e.right_inv]; exact S₂.mapsTo_invFun j hy
      have h_symm : AnalyticAt ℝ (fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => e.symm.chartFun j i p.2) (a, y) :=
        AnalyticAt.comp (f := fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => p.2)
          (g := fun z => e.symm.chartFun j i z) (e.invFun_analytic j i y hy_dom) analyticAt_snd
      have h_fderiv : AnalyticAt ℝ (fun u => fderiv ℝ (e.chartFun i j) u) x :=
        (e.toFun_analytic i j x hx_chart).fderiv
      have h_vec : AnalyticAt ℝ (F.localVec α i) (a, x) :=
        F.analytic α i (a, x) ⟨ha, S₁.mapsTo_toFun i hi⟩
      have hc1 : AnalyticAt ℝ
          (fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => fderiv ℝ (e.chartFun i j) (e.symm.chartFun j i p.2))
          (a, y) :=
        AnalyticAt.comp (f := fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => e.symm.chartFun j i p.2)
          (g := fun u => fderiv ℝ (e.chartFun i j) u) h_fderiv h_symm
      have hc2 : AnalyticAt ℝ
          (fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => F.localVec α i (p.1, e.symm.chartFun j i p.2))
          (a, y) :=
        AnalyticAt.comp (f := fun p : (Fin m → ℝ) × (Fin 2 → ℝ) => (p.1, e.symm.chartFun j i p.2))
          (g := F.localVec α i) h_vec (analyticAt_fst.prod h_symm)
      exact ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ)).analyticAt_bilinear _).comp (hc2.prod hc1)
    param_compat := fun α β j a y ha hy => by
      obtain ⟨i, hi⟩ := S₁.exists_chart (e.invFun (S₂.invFun j y))
      rw [heq_chart β j i (P.trans α β a) y (P.trans_mem_target ha) hy hi,
        heq_chart α j i a y ha.1 hy hi,
        F.param_compat α β i a _ ha (S₁.mapsTo_toFun i hi)]
    surface_compat := fun α j₁ j₂ a y ha hy => by
      have hy1 : y ∈ S₂.target j₁ := hy.1
      have hy2 : S₂.trans j₁ j₂ y ∈ S₂.target j₂ := S₂.trans_mem_target hy
      have hpt : S₂.invFun j₂ (S₂.trans j₁ j₂ y) = S₂.invFun j₁ y := by
        unfold RealAnalyticManifold.trans; exact S₂.left_inv j₂ hy.2
      obtain ⟨i, hi⟩ := S₁.exists_chart (e.invFun (S₂.invFun j₁ y))
      rw [heq_chart α j₁ i a y ha hy1 hi,
        heq_chart α j₂ i a (S₂.trans j₁ j₂ y) ha hy2 (by rwa [hpt]), hpt]
      set x := S₁.toFun i (e.invFun (S₂.invFun j₁ y))
      have hx1 : x ∈ e.chartDom i j₁ := by
        refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
        change e.toFun (S₁.invFun i (S₁.toFun i (e.invFun (S₂.invFun j₁ y)))) ∈ S₂.dom j₁
        rw [S₁.left_inv i hi, e.right_inv]; exact S₂.mapsTo_invFun j₁ hy1
      have h_val : e.chartFun i j₁ x = y := by
        simp only [RealAnalyticDiffeo.chartFun, x]
        rw [S₁.left_inv i hi, e.right_inv, S₂.right_inv j₁ hy1]
      have hcomp : HasFDerivAt (fun u => S₂.trans j₁ j₂ (e.chartFun i j₁ u))
          ((fderiv ℝ (S₂.trans j₁ j₂) y).comp (fderiv ℝ (e.chartFun i j₁) x)) x := by
        have h1 := (e.toFun_analytic i j₁ x hx1).differentiableAt
        have h2 : DifferentiableAt ℝ (S₂.trans j₁ j₂) (e.chartFun i j₁ x) := by
          rw [h_val]; exact (S₂.trans_analytic j₁ j₂ y hy).differentiableAt
        have hc := h2.hasFDerivAt.comp x h1.hasFDerivAt
        rwa [h_val] at hc
      have hev : (fun u => S₂.trans j₁ j₂ (e.chartFun i j₁ u)) =ᶠ[𝓝 x] e.chartFun i j₂ := by
        filter_upwards [(e.chartDom_open i j₁).mem_nhds hx1] with u hu
        simp only [RealAnalyticDiffeo.chartFun, RealAnalyticManifold.trans]
        rw [S₂.left_inv j₁ hu.2]
      have hfderiv : (fderiv ℝ (S₂.trans j₁ j₂) y).comp (fderiv ℝ (e.chartFun i j₁) x) =
          fderiv ℝ (e.chartFun i j₂) x :=
        (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
      rw [← hfderiv, ContinuousLinearMap.comp_apply] }

lemma AnalyticVectorFieldFamily.eval_pushforward {m : ℕ} {P : RealAnalyticManifold m}
    {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (F : AnalyticVectorFieldFamily P S₁) (p : P.carrier) :
    (F.pushforward e).eval p = (F.eval p).pushforward e := by
  cases F
  simp only [AnalyticVectorFieldFamily.eval, AnalyticVectorFieldFamily.pushforward,
    AnalyticVectorField.pushforward]

lemma isIntegralCurve_pushforward {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {X : AnalyticVectorField S₁} {γ : ℝ → S₁.carrier}
    (hγ : IsIntegralCurve X γ) :
    IsIntegralCurve (X.pushforward e) (e.toFun ∘ γ) := by
  refine ⟨e.continuous_toFun.comp hγ.1, fun t j hj => ?_⟩
  obtain ⟨i, hi⟩ := S₁.exists_chart (γ t)
  have hγt : HasDerivAt (fun s => S₁.toFun i (γ s)) (X.localVec i (S₁.toFun i (γ t))) t :=
    hγ.2 t i hi
  have hx_chart : S₁.toFun i (γ t) ∈ e.chartDom i j := by
    refine ⟨S₁.mapsTo_toFun i hi, ?_⟩
    change e.toFun (S₁.invFun i (S₁.toFun i (γ t))) ∈ S₂.dom j
    rw [S₁.left_inv i hi]; exact hj
  have h_e : HasFDerivAt (e.chartFun i j)
      (fderiv ℝ (e.chartFun i j) (S₁.toFun i (γ t))) (S₁.toFun i (γ t)) :=
    (e.toFun_analytic i j _ hx_chart).differentiableAt.hasFDerivAt
  have hcomp : HasDerivAt (e.chartFun i j ∘ fun s => S₁.toFun i (γ s))
      (fderiv ℝ (e.chartFun i j) (S₁.toFun i (γ t)) (X.localVec i (S₁.toFun i (γ t)))) t :=
    h_e.comp_hasDerivAt t hγt
  have hev : (e.chartFun i j ∘ fun s => S₁.toFun i (γ s)) =ᶠ[𝓝 t]
      fun s => S₂.toFun j ((e.toFun ∘ γ) s) := by
    have hopen : IsOpen (γ ⁻¹' S₁.dom i) := (S₁.dom_open i).preimage hγ.1
    filter_upwards [hopen.mem_nhds hi] with s hs
    simp only [RealAnalyticDiffeo.chartFun, Function.comp_apply]
    rw [S₁.left_inv i hs]
  have hderiv_eq := hcomp.congr_of_eventuallyEq hev.symm
  have hj' : e.toFun (γ t) ∈ S₂.dom j := hj
  have hval : (X.pushforward e).localVec j (S₂.toFun j (e.toFun (γ t))) =
      fderiv ℝ (e.chartFun i j) (S₁.toFun i (γ t)) (X.localVec i (S₁.toFun i (γ t))) := by
    have hy : S₂.toFun j (e.toFun (γ t)) ∈ S₂.target j := S₂.mapsTo_toFun j hj'
    have hinv : e.invFun (S₂.invFun j (S₂.toFun j (e.toFun (γ t)))) = γ t := by
      rw [S₂.left_inv j hj', e.left_inv]
    rw [X.pushforward_localVec e hy (by rwa [hinv]), hinv]
  simpa only [Function.comp_apply, hval] using hderiv_eq

lemma isIntegralCurve_congr {S : RealAnalyticSurface} {X Y : AnalyticVectorField S}
    (h : ∀ i x, x ∈ S.target i → X.localVec i x = Y.localVec i x) {γ : ℝ → S.carrier} :
    IsIntegralCurve X γ ↔ IsIntegralCurve Y γ := by
  constructor <;> rintro ⟨hcont, hderiv⟩ <;> refine ⟨hcont, fun t i hi => ?_⟩
  · rw [← h i (S.toFun i (γ t)) (S.mapsTo_toFun i hi)]
    exact hderiv t i hi
  · rw [h i (S.toFun i (γ t)) (S.mapsTo_toFun i hi)]
    exact hderiv t i hi

lemma AnalyticVectorField.pushforward_symm_pushforward_eqOn {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (X : AnalyticVectorField S₁) :
    ∀ i x, x ∈ S₁.target i →
      ((X.pushforward e).pushforward e.symm).localVec i x = X.localVec i x := by
  intro i x hx
  obtain ⟨j, hj⟩ := S₂.exists_chart (e.toFun (S₁.invFun i x))
  have h1 := (X.pushforward e).pushforward_localVec e.symm hx (i := j) hj
  rw [h1]
  change (fderiv ℝ (e.symm.chartFun j i) (S₂.toFun j (e.toFun (S₁.invFun i x))))
    ((X.pushforward e).localVec j (S₂.toFun j (e.toFun (S₁.invFun i x)))) = X.localVec i x
  set y := S₂.toFun j (e.toFun (S₁.invFun i x))
  have hy : y ∈ S₂.target j := S₂.mapsTo_toFun j hj
  have hinv : e.invFun (S₂.invFun j y) = S₁.invFun i x := by
    simp only [y]; rw [S₂.left_inv j hj, e.left_inv]
  have h2 := X.pushforward_localVec e hy (i := i) (by rw [hinv]; exact S₁.mapsTo_invFun i hx)
  rw [h2, hinv, S₁.right_inv i hx]
  have hx_dom : x ∈ e.chartDom i j := ⟨hx, hj⟩
  have hy_dom : y ∈ e.symm.chartDom j i := by
    refine ⟨hy, ?_⟩
    change e.invFun (S₂.invFun j y) ∈ S₁.dom i
    rw [hinv]; exact S₁.mapsTo_invFun i hx
  have hcomp : HasFDerivAt (fun u => e.symm.chartFun j i (e.chartFun i j u))
      ((fderiv ℝ (e.symm.chartFun j i) y).comp (fderiv ℝ (e.chartFun i j) x)) x := by
    have hd1 := (e.toFun_analytic i j x hx_dom).differentiableAt
    have hd2 : DifferentiableAt ℝ (e.symm.chartFun j i) (e.chartFun i j x) :=
      (e.invFun_analytic j i y hy_dom).differentiableAt
    exact hd2.hasFDerivAt.comp x hd1.hasFDerivAt
  have hev : (fun u => e.symm.chartFun j i (e.chartFun i j u)) =ᶠ[𝓝 x] id := by
    filter_upwards [(e.chartDom_open i j).mem_nhds hx_dom] with u hu
    simp only [RealAnalyticDiffeo.chartFun, RealAnalyticDiffeo.symm, id_eq]
    rw [S₂.left_inv j hu.2, e.left_inv, S₁.right_inv i hu.1]
  have hid : (fderiv ℝ (e.symm.chartFun j i) y).comp (fderiv ℝ (e.chartFun i j) x) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
    (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm.trans (hasFDerivAt_id x).fderiv
  change ((fderiv ℝ (e.symm.chartFun j i) y).comp (fderiv ℝ (e.chartFun i j) x)) (X.localVec i x) =
    X.localVec i x
  rw [hid, ContinuousLinearMap.id_apply]

lemma isPeriodicOrbit_pushforward_iff {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {X : AnalyticVectorField S₁} {O : Set S₁.carrier} :
    IsPeriodicOrbit (X.pushforward e) (e.toFun '' O) ↔ IsPeriodicOrbit X O := by
  constructor
  · rintro ⟨γ, T, hT, hper, ⟨t₁, t₂, hne⟩, hcurve, hrange⟩
    refine ⟨e.invFun ∘ γ, T, hT, fun t => by simp [hper t],
      ⟨t₁, t₂, fun h => hne (by have h' := congrArg e.toFun h; simp only [Function.comp_apply] at h'; rwa [e.right_inv, e.right_inv] at h')⟩, ?_, ?_⟩
    · exact (isIntegralCurve_congr (X.pushforward_symm_pushforward_eqOn e)).mp
        (isIntegralCurve_pushforward e.symm hcurve)
    · ext x
      simp only [mem_range, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩
        have ht : γ t ∈ e.toFun '' O := by rw [← hrange]; exact ⟨t, rfl⟩
        rcases ht with ⟨y, hy, hyEq⟩
        rwa [← hyEq, e.left_inv]
      · intro hx
        have hmem : e.toFun x ∈ Set.range γ := by rw [hrange]; exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨t, ht⟩
        exact ⟨t, by rw [ht, e.left_inv]⟩
  · rintro ⟨γ, T, hT, hper, ⟨t₁, t₂, hne⟩, hcurve, hrange⟩
    refine ⟨e.toFun ∘ γ, T, hT, fun t => by simp [hper t],
      ⟨t₁, t₂, fun h => hne (by have h' := congrArg e.invFun h; simp only [Function.comp_apply] at h'; rwa [e.left_inv, e.left_inv] at h')⟩,
      isIntegralCurve_pushforward e hcurve, ?_⟩
    rw [← hrange, Set.range_comp]

lemma isIsolatedPeriodicOrbit_pushforward_iff {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {X : AnalyticVectorField S₁} {O : Set S₁.carrier} :
    IsIsolatedPeriodicOrbit (X.pushforward e) (e.toFun '' O) ↔ IsIsolatedPeriodicOrbit X O := by
  constructor
  · rintro ⟨hper, W, hWopen, hOW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward_iff e).mp hper,
      e.toFun ⁻¹' W, hWopen.preimage e.continuous_toFun,
      fun x hx => hOW ⟨x, hx, rfl⟩, fun O' hO' hO'W => ?_⟩
    have h1 : e.toFun '' O' = e.toFun '' O :=
      hiso (e.toFun '' O') ((isPeriodicOrbit_pushforward_iff e).mpr hO') (Set.image_subset_iff.mpr hO'W)
    exact e.left_inv.injective.image_injective h1
  · rintro ⟨hper, W, hWopen, hOW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward_iff e).mpr hper,
      e.invFun ⁻¹' W, hWopen.preimage e.continuous_invFun,
      fun y ⟨x, hx, hxy⟩ => by
        show e.invFun y ∈ W
        rw [← hxy, e.left_inv]
        exact hOW hx,
      fun O' hO' hO'W => ?_⟩
    set O₁ := e.invFun '' O'
    have hO'_eq : e.toFun '' O₁ = O' := by
      ext y; simp only [O₁, mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv]
      · intro hy; exact ⟨e.invFun y, ⟨y, hy, rfl⟩, e.right_inv y⟩
    have hO₁_per : IsPeriodicOrbit X O₁ :=
      (isPeriodicOrbit_pushforward_iff e).mp (by rwa [hO'_eq])
    have hO₁_sub : O₁ ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩; exact hO'W hy
    have hEq := hiso O₁ hO₁_per hO₁_sub
    rw [← hO'_eq, hEq]

lemma hasUniformFiniteness_of_diffeo {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    (h1 : HasUniformFiniteness S₁) : HasUniformFiniteness S₂ := by
  intro m P _ F
  obtain ⟨N, hN⟩ := h1 m P ‹_› (F.pushforward e.symm)
  refine ⟨N, fun p => ?_⟩
  have hF : (F.pushforward e.symm).eval p = (F.eval p).pushforward e.symm :=
    F.eval_pushforward e.symm p
  have hcard : {O : Set S₂.carrier | IsIsolatedPeriodicOrbit (F.eval p) O}.encard =
      {O : Set S₁.carrier | IsIsolatedPeriodicOrbit ((F.pushforward e.symm).eval p) O}.encard := by
    rw [hF]
    have himg : (fun O : Set S₂.carrier => e.invFun '' O) ''
        {O : Set S₂.carrier | IsIsolatedPeriodicOrbit (F.eval p) O} =
        {O : Set S₁.carrier | IsIsolatedPeriodicOrbit ((F.eval p).pushforward e.symm) O} := by
      ext O₁
      simp only [mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨O₂, hO₂, rfl⟩
        exact (isIsolatedPeriodicOrbit_pushforward_iff e.symm).mpr hO₂
      · intro hO₁
        have hcomp : e.symm.toFun '' (e.toFun '' O₁) = O₁ := by
          ext x; simp only [RealAnalyticDiffeo.symm, mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [e.left_inv]
          · intro hx; exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv x⟩
        refine ⟨e.toFun '' O₁, ?_, hcomp⟩
        exact (isIsolatedPeriodicOrbit_pushforward_iff e.symm).mp (by rwa [hcomp])
    rw [← himg]
    exact (e.right_inv.injective.image_injective.encard_image _).symm
  rw [hcard]
  exact hN p

/-! ## 2. Global ODE uniqueness on real analytic surfaces & hyperbolic pushforward -/

/-- Two integral curves of a real analytic vector field agreeing at one time coincide
everywhere (by local Lipschitzness of analytic maps and `ODE_solution_unique_of_eventually`). -/
theorem integralCurve_unique {S : RealAnalyticSurface} {X : AnalyticVectorField S}
    {γ₁ γ₂ : ℝ → S.carrier} (h₁ : IsIntegralCurve X γ₁) (h₂ : IsIntegralCurve X γ₂)
    {t₀ : ℝ} (heq : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ := by
  let E : Set ℝ := {t : ℝ | γ₁ t = γ₂ t}
  have hclosed : IsClosed E := isClosed_eq h₁.1 h₂.1
  have hopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨i, hi⟩ := S.exists_chart (γ₁ t)
    have hi2 : γ₂ t ∈ S.dom i := by rwa [← ht]
    have hcontDiff : ContDiffAt ℝ 1 (X.localVec i) (S.toFun i (γ₁ t)) :=
      (X.analytic i _ (S.mapsTo_toFun i hi)).contDiffAt.of_le (by exact_mod_cast le_top)
    obtain ⟨K, U, hU_nhds, hLip⟩ := hcontDiff.exists_lipschitzOnWith
    have hU_open : ∃ V : Set (Fin 2 → ℝ), IsOpen V ∧ S.toFun i (γ₁ t) ∈ V ∧ V ⊆ U ∩ S.target i := by
      have hmem : U ∩ S.target i ∈ 𝓝 (S.toFun i (γ₁ t)) :=
        Filter.inter_mem hU_nhds ((S.target_open i).mem_nhds (S.mapsTo_toFun i hi))
      exact mem_nhds_iff.mp hmem |> fun ⟨V, hVsub, hVopen, hVmem⟩ => ⟨V, hVopen, hVmem, hVsub⟩
    obtain ⟨V, hVopen, hVmem, hVsub⟩ := hU_open
    have h1_nhds : ∀ᶠ s in 𝓝 t, γ₁ s ∈ S.dom i ∧ S.toFun i (γ₁ s) ∈ V := by
      have hdom : γ₁ ⁻¹' S.dom i ∈ 𝓝 t := (S.dom_open i).preimage h₁.1 |>.mem_nhds hi
      have hcont : ContinuousAt (fun s => S.toFun i (γ₁ s)) t :=
        (S.toFun_cont i _ hi).continuousAt ((S.dom_open i).mem_nhds hi) |>.comp h₁.1.continuousAt
      exact Filter.inter_mem hdom (hcont.preimage_mem_nhds (hVopen.mem_nhds hVmem))
    have h2_nhds : ∀ᶠ s in 𝓝 t, γ₂ s ∈ S.dom i ∧ S.toFun i (γ₂ s) ∈ V := by
      have hdom : γ₂ ⁻¹' S.dom i ∈ 𝓝 t := (S.dom_open i).preimage h₂.1 |>.mem_nhds hi2
      have hcont : ContinuousAt (fun s => S.toFun i (γ₂ s)) t :=
        (S.toFun_cont i _ hi2).continuousAt ((S.dom_open i).mem_nhds hi2) |>.comp h₂.1.continuousAt
      have hVmem2 : S.toFun i (γ₂ t) ∈ V := by rwa [← ht]
      exact Filter.inter_mem hdom (hcont.preimage_mem_nhds (hVopen.mem_nhds hVmem2))
    have hode : (fun s => S.toFun i (γ₁ s)) =ᶠ[𝓝 t] (fun s => S.toFun i (γ₂ s)) :=
      ODE_solution_unique_of_eventually (K := K) (v := fun _ => X.localVec i) (s := fun _ => U)
        (Filter.Eventually.of_forall fun _ => hLip)
        (h1_nhds.mono fun s hs => ⟨h₁.2 s i hs.1, (hVsub hs.2).1⟩)
        (h2_nhds.mono fun s hs => ⟨h₂.2 s i hs.1, (hVsub hs.2).1⟩)
        (congrArg (S.toFun i) ht)
    filter_upwards [hode, h1_nhds, h2_nhds] with s hs hs1 hs2
    change γ₁ s = γ₂ s
    rw [← S.left_inv i hs1.1, ← S.left_inv i hs2.1, hs]
  have huniv : E = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, heq⟩
  funext t
  have : t ∈ E := by rw [huniv]; trivial
  exact this

lemma det2_linearMap_apply (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (u v : Fin 2 → ℝ) :
    det2 (L u) (L v) = LinearMap.det L * det2 u v := by
  have hL : ∀ w : Fin 2 → ℝ, w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
    intro w; ext k; fin_cases k <;> simp
  set a := L (Pi.single 0 1) 0
  set b := L (Pi.single 1 1) 0
  set c := L (Pi.single 0 1) 1
  set d := L (Pi.single 1 1) 1
  have hLw : ∀ w : Fin 2 → ℝ, L w 0 = a * w 0 + b * w 1 ∧ L w 1 = c * w 0 + d * w 1 := by
    intro w
    conv_lhs => rw [hL w]
    conv_rhs => rw [hL w]
    simp [map_add, map_smul, a, b, c, d, mul_comm]
  have hdet : LinearMap.det L = a * d - b * c := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) L, Matrix.det_fin_two]
    simp [a, b, c, d]
  have hu := hLw u
  have hv := hLw v
  simp only [det2, hu.1, hu.2, hv.1, hv.2, hdet]
  ring

lemma hasTransverseFirstReturn_pushforward {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {X : AnalyticVectorField S₁} {O : Set S₁.carrier} {r : ℝ → ℝ} {δ : ℝ}
    (h : HasTransverseFirstReturn X O r δ) :
    ∃ δ₁, HasTransverseFirstReturn (X.pushforward e) (e.toFun '' O) r δ₁ := by
  rcases h with ⟨hδ, δ', hδ', hδ'le, hr_an, hr0, hr'0, i, σ, τ, γ,
    hσ_tgt, hσ_an, hσ0, hdet, hτ_cont, hτ_pos, hr_maps, hγ_prop, hγ0_per, hγ0_range⟩
  obtain ⟨j, hj⟩ := S₂.exists_chart (e.toFun (S₁.invFun i (σ 0)))
  have hσ0_dom : σ 0 ∈ e.chartDom i j := ⟨hσ_tgt 0 ⟨neg_lt_zero.mpr hδ, hδ⟩, hj⟩
  have hσ_cont : ContinuousAt σ 0 :=
    (hσ_an 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).continuousAt
  have hpre : σ ⁻¹' e.chartDom i j ∈ 𝓝 (0 : ℝ) :=
    hσ_cont.preimage_mem_nhds ((e.chartDom_open i j).mem_nhds hσ0_dom)
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hpre
  set δ₁ := min δ ε₁
  have hδ₁_pos : 0 < δ₁ := lt_min hδ hε₁_pos
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hr_cont0 : ContinuousAt r 0 := (hr_an 0 ⟨neg_lt_zero.mpr hδ', hδ'⟩).continuousAt
  have hr_pre : r ⁻¹' Ioo (-δ₁) δ₁ ∈ 𝓝 (0 : ℝ) :=
    hr_cont0.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hr0]; exact ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩))
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.mem_nhds_iff.mp hr_pre
  set δ₁' := min (min δ' δ₁) ε₂
  have hδ₁'_pos : 0 < δ₁' := lt_min (lt_min hδ' hδ₁_pos) hε₂_pos
  have hδ₁'_le_δ' : δ₁' ≤ δ' := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ₁'_le_δ₁ : δ₁' ≤ δ₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsub_dom : ∀ s ∈ Ioo (-δ₁) δ₁, σ s ∈ e.chartDom i j := by
    intro s hs
    apply hε₁_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right δ ε₁)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_right δ ε₁)⟩
  let σ₂ : ℝ → Fin 2 → ℝ := fun s => e.chartFun i j (σ s)
  refine ⟨δ₁, hδ₁_pos, δ₁', hδ₁'_pos, hδ₁'_le_δ₁,
    hr_an.mono (Ioo_subset_Ioo (neg_le_neg hδ₁'_le_δ') hδ₁'_le_δ'), hr0, hr'0,
    j, σ₂, τ, fun s => e.toFun ∘ γ s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact S₂.mapsTo_toFun j (hsub_dom s hs).2
  · intro s hs
    exact (e.toFun_analytic i j _ (hsub_dom s hs)).comp
      (hσ_an s ⟨lt_of_le_of_lt (neg_le_neg hδ₁_le_δ) hs.1, lt_of_lt_of_le hs.2 hδ₁_le_δ⟩)
  · simp only [σ₂, RealAnalyticDiffeo.chartFun]
    rw [S₂.left_inv j hj]
    exact ⟨S₁.invFun i (σ 0), hσ0, rfl⟩
  · have hσ'_has : HasDerivAt σ (deriv σ 0) 0 :=
      (hσ_an 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).differentiableAt.hasDerivAt
    have he_has : HasFDerivAt (e.chartFun i j) (fderiv ℝ (e.chartFun i j) (σ 0)) (σ 0) :=
      (e.toFun_analytic i j _ hσ0_dom).differentiableAt.hasFDerivAt
    have hσ₂_deriv : deriv σ₂ 0 = fderiv ℝ (e.chartFun i j) (σ 0) (deriv σ 0) :=
      (he_has.comp_hasDerivAt 0 hσ'_has).deriv
    have hX_val : (X.pushforward e).localVec j (σ₂ 0) =
        fderiv ℝ (e.chartFun i j) (σ 0) (X.localVec i (σ 0)) := by
      have hy : σ₂ 0 ∈ S₂.target j := S₂.mapsTo_toFun j hj
      have hinv : e.invFun (S₂.invFun j (σ₂ 0)) = S₁.invFun i (σ 0) := by
        simp only [σ₂, RealAnalyticDiffeo.chartFun]; rw [S₂.left_inv j hj, e.left_inv]
      rw [X.pushforward_localVec e hy (i := i) (by rw [hinv]; exact S₁.mapsTo_invFun i hσ0_dom.1),
        hinv, S₁.right_inv i hσ0_dom.1]
    rw [hσ₂_deriv, hX_val]
    have hdet_mul := det2_linearMap_apply (fderiv ℝ (e.chartFun i j) (σ 0)).toLinearMap
      (deriv σ 0) (X.localVec i (σ 0))
    change det2 ((fderiv ℝ (e.chartFun i j) (σ 0)).toLinearMap (deriv σ 0))
      ((fderiv ℝ (e.chartFun i j) (σ 0)).toLinearMap (X.localVec i (σ 0))) ≠ 0
    rw [hdet_mul]
    apply mul_ne_zero _ hdet
    -- `fderiv (e.chartFun i j) (σ 0)` is invertible with inverse `fderiv (e.symm.chartFun j i) (σ₂ 0)`.
    have hy_dom : σ₂ 0 ∈ e.symm.chartDom j i := by
      refine ⟨S₂.mapsTo_toFun j hj, ?_⟩
      change e.invFun (S₂.invFun j (σ₂ 0)) ∈ S₁.dom i
      simp only [σ₂, RealAnalyticDiffeo.chartFun]
      rw [S₂.left_inv j hj, e.left_inv]; exact S₁.mapsTo_invFun i hσ0_dom.1
    have hcomp : HasFDerivAt (e.symm.chartFun j i ∘ e.chartFun i j)
        ((fderiv ℝ (e.symm.chartFun j i) (σ₂ 0)).comp (fderiv ℝ (e.chartFun i j) (σ 0))) (σ 0) :=
      (e.invFun_analytic j i _ hy_dom).differentiableAt.hasFDerivAt.comp (σ 0) he_has
    have hev : (e.symm.chartFun j i ∘ e.chartFun i j) =ᶠ[𝓝 (σ 0)] id := by
      filter_upwards [(e.chartDom_open i j).mem_nhds hσ0_dom] with u hu
      simp only [Function.comp_apply, RealAnalyticDiffeo.chartFun, RealAnalyticDiffeo.symm, id_eq]
      rw [S₂.left_inv j hu.2, e.left_inv, S₁.right_inv i hu.1]
    have hid : (fderiv ℝ (e.symm.chartFun j i) (σ₂ 0)).toLinearMap.comp
        (fderiv ℝ (e.chartFun i j) (σ 0)).toLinearMap = LinearMap.id := by
      have h1 : (fderiv ℝ (e.symm.chartFun j i) (σ₂ 0)).comp (fderiv ℝ (e.chartFun i j) (σ 0)) =
          ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
        (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm.trans (hasFDerivAt_id (σ 0)).fderiv
      exact congrArg ContinuousLinearMap.toLinearMap h1
    intro hdet0
    have hmul := congrArg LinearMap.det hid
    rw [LinearMap.det_comp, hdet0, mul_zero, LinearMap.det_id] at hmul
    exact zero_ne_one hmul
  · exact hτ_cont.mono (Ioo_subset_Ioo (neg_le_neg hδ₁'_le_δ') hδ₁'_le_δ')
  · intro s hs
    exact hτ_pos s ⟨lt_of_le_of_lt (neg_le_neg hδ₁'_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ₁'_le_δ'⟩
  · intro s hs
    apply hε₂_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  · intro s hs
    have hs' : s ∈ Ioo (-δ') δ' :=
      ⟨lt_of_le_of_lt (neg_le_neg hδ₁'_le_δ') hs.1, lt_of_lt_of_le hs.2 hδ₁'_le_δ'⟩
    have hs₁ : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨lt_of_le_of_lt (neg_le_neg hδ₁'_le_δ₁) hs.1, lt_of_lt_of_le hs.2 hδ₁'_le_δ₁⟩
    have hrs₁ : r s ∈ Ioo (-δ₁) δ₁ := by
      apply hε₂_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    rcases hγ_prop s hs' with ⟨hc, h0, hτ, hno⟩
    refine ⟨isIntegralCurve_pushforward e hc, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, h0, σ₂, RealAnalyticDiffeo.chartFun]
      rw [S₂.left_inv j (hsub_dom s hs₁).2]
    · simp only [Function.comp_apply, hτ, σ₂, RealAnalyticDiffeo.chartFun]
      rw [S₂.left_inv j (hsub_dom (r s) hrs₁).2]
    · intro t ht hmem
      rcases hmem with ⟨_, ⟨u, hu, rfl⟩, hu_eq⟩
      simp only [σ₂, RealAnalyticDiffeo.chartFun] at hu_eq
      rw [S₂.left_inv j (hsub_dom u hu).2] at hu_eq
      have hγt : γ s t = S₁.invFun i (σ u) := e.left_inv.injective hu_eq.symm
      exact hno t ht ⟨σ u, ⟨u, ⟨lt_of_le_of_lt (neg_le_neg hδ₁_le_δ) hu.1,
        lt_of_lt_of_le hu.2 hδ₁_le_δ⟩, rfl⟩, hγt.symm⟩
  · intro t; simp [hγ0_per t]
  · rw [Set.range_comp, hγ0_range]

lemma isHyperbolicPeriodicOrbit_pushforward_iff {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {X : AnalyticVectorField S₁} {O : Set S₁.carrier} :
    IsHyperbolicPeriodicOrbit (X.pushforward e) (e.toFun '' O) ↔ IsHyperbolicPeriodicOrbit X O := by
  constructor
  · rintro ⟨hiso, r, δ, hret, hmul⟩
    refine ⟨(isIsolatedPeriodicOrbit_pushforward_iff e).mp hiso, ?_⟩
    obtain ⟨δ₁, hret₁⟩ := hasTransverseFirstReturn_pushforward e.symm hret
    have hO : e.symm.toFun '' (e.toFun '' O) = O := by
      ext x; simp only [RealAnalyticDiffeo.symm, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [e.left_inv]
      · intro hx; exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv x⟩
    rw [hO] at hret₁
    -- Transport `HasTransverseFirstReturn` across `pushforward_symm_pushforward_eqOn`.
    rcases hret₁ with ⟨hδ₁, δ₁', hδ₁', hδ₁'le, hr_an, hr0, hr'0, i, σ, τ, γ,
      hσ_tgt, hσ_an, hσ0, hdet, hτ_cont, hτ_pos, hr_maps, hγ_prop, hγ0_per, hγ0_range⟩
    refine ⟨r, δ₁, ⟨hδ₁, δ₁', hδ₁', hδ₁'le, hr_an, hr0, hr'0, i, σ, τ, γ,
      hσ_tgt, hσ_an, hσ0, ?_, hτ_cont, hτ_pos, hr_maps, ?_, hγ0_per, hγ0_range⟩, hmul⟩
    · rwa [X.pushforward_symm_pushforward_eqOn e i (σ 0) (hσ_tgt 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩)] at hdet
    · intro s hs
      rcases hγ_prop s hs with ⟨hc, h0, hτ, hno⟩
      exact ⟨(isIntegralCurve_congr (X.pushforward_symm_pushforward_eqOn e)).mp hc, h0, hτ, hno⟩
  · rintro ⟨hiso, r, δ, hret, hmul⟩
    obtain ⟨δ₁, hret₁⟩ := hasTransverseFirstReturn_pushforward e hret
    exact ⟨(isIsolatedPeriodicOrbit_pushforward_iff e).mpr hiso, r, δ₁, hret₁, hmul⟩

lemma unbounded_hyperbolic_of_diffeo {S₁ S₂ : RealAnalyticSurface}
    (e : RealAnalyticDiffeo S₁.toRealAnalyticManifold S₂.toRealAnalyticManifold)
    {P : RealAnalyticManifold 2} (F : AnalyticVectorFieldFamily P S₁)
    (hunb : ∀ N : ℕ, ∃ p : P.carrier,
      (N : ℕ∞) ≤ {O : Set S₁.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O}.encard) :
    ∃ G : AnalyticVectorFieldFamily P S₂,
      ∀ N : ℕ, ∃ p : P.carrier,
        (N : ℕ∞) ≤ {O : Set S₂.carrier | IsHyperbolicPeriodicOrbit (G.eval p) O}.encard := by
  refine ⟨F.pushforward e, fun N => ?_⟩
  obtain ⟨p, hp⟩ := hunb N
  refine ⟨p, ?_⟩
  rw [F.eval_pushforward e p]
  have himg : (fun O : Set S₁.carrier => e.toFun '' O) ''
      {O : Set S₁.carrier | IsHyperbolicPeriodicOrbit (F.eval p) O} =
      {O : Set S₂.carrier | IsHyperbolicPeriodicOrbit ((F.eval p).pushforward e) O} := by
    ext O₂; simp only [mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨O₁, hO₁, rfl⟩; exact (isHyperbolicPeriodicOrbit_pushforward_iff e).mpr hO₁
    · intro hO₂
      have hcomp : e.toFun '' (e.invFun '' O₂) = O₂ := by
        ext y; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv]
        · intro hy; exact ⟨e.invFun y, ⟨y, hy, rfl⟩, e.right_inv y⟩
      refine ⟨e.invFun '' O₂, (isHyperbolicPeriodicOrbit_pushforward_iff e).mp (by rwa [hcomp]), hcomp⟩
  rw [← himg, e.left_inv.injective.image_injective.encard_image]
  exact hp

/-! ## 3. Positive direction on `ℝP²`: lifting through `S² → ℝP²` (§2) -/

/-- Path lifting for a free continuous 2-sheeted covering `π : X → Y` with deck involution `ι`
and evenly covered neighborhoods around every point of `X`. -/
lemma doubleCover_path_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} {ι : X → X}
    (_hπ : Continuous π) (hι : Continuous ι) (hsurj : Function.Surjective π)
    (hι_inv : ∀ x, ι (ι x) = x) (hι_free : ∀ x, ι x ≠ x)
    (hfib : ∀ x₁ x₂, π x₁ = π x₂ ↔ x₁ = x₂ ∨ x₁ = ι x₂)
    (hlocal : ∀ x : X, ∃ (W : Set X) (s : Y → X),
      IsOpen W ∧ x ∈ W ∧ Disjoint W (ι '' W) ∧ IsOpen (π '' W) ∧
      ContinuousOn s (π '' W) ∧ (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) ∧
      (∀ w ∈ W, s (π w) = w))
    {γ : ℝ → Y} (hγ : Continuous γ) {x₀ : X} (hx₀ : π x₀ = γ 0) :
    ∃ γ_up : ℝ → X, Continuous γ_up ∧ γ_up 0 = x₀ ∧ ∀ t, π (γ_up t) = γ t := by
  -- Uniqueness of continuous lifts on any connected set `I` containing `t₀`:
  have huniq : ∀ (I : Set ℝ) (_hI : IsPreconnected I) (t₀ : ℝ) (_ht₀ : t₀ ∈ I)
      (f g : ℝ → X), ContinuousOn f I → ContinuousOn g I →
      (∀ t ∈ I, π (f t) = γ t) → (∀ t ∈ I, π (g t) = γ t) → f t₀ = g t₀ →
      ∀ t ∈ I, f t = g t := by
    intro I hI t₀ ht₀ f g hf hg hπf hπg h0
    let A := {t ∈ I | f t = g t}
    let B := {t ∈ I | f t = ι (g t)}
    have hcov : I ⊆ A ∪ B := by
      intro t ht
      have h := (hfib (f t) (g t)).mp ((hπf t ht).trans (hπg t ht).symm)
      exact h.elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr ⟨ht, h⟩)
    have hA_open : ∃ U : Set ℝ, IsOpen U ∧ I ∩ U = A := by
      refine ⟨interior {t | t ∈ I → f t = g t}, isOpen_interior, ?_⟩
      ext t; constructor
      · rintro ⟨htI, htInt⟩; exact ⟨htI, interior_subset htInt htI⟩
      · rintro ⟨htI, hfg⟩
        refine ⟨htI, mem_interior.mpr ?_⟩
        obtain ⟨W, _, hWopen, hftW, hdisj, _, _, _, _⟩ := hlocal (f t)
        have hf_pre : ∃ δ₁ > 0, ∀ s ∈ I, |s - t| < δ₁ → f s ∈ W := by
          have := (hf t htI).preimage_mem_nhdsWithin (hWopen.mem_nhds hftW)
          rw [Metric.mem_nhdsWithin_iff] at this
          obtain ⟨δ₁, hδ₁, hsub⟩ := this
          exact ⟨δ₁, hδ₁, fun s hs hlt => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩
        have hg_pre : ∃ δ₂ > 0, ∀ s ∈ I, |s - t| < δ₂ → g s ∈ W := by
          have hgtW : g t ∈ W := by rwa [← hfg]
          have := (hg t htI).preimage_mem_nhdsWithin (hWopen.mem_nhds hgtW)
          rw [Metric.mem_nhdsWithin_iff] at this
          obtain ⟨δ₂, hδ₂, hsub⟩ := this
          exact ⟨δ₂, hδ₂, fun s hs hlt => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩
        obtain ⟨δ₁, hδ₁, hfW⟩ := hf_pre
        obtain ⟨δ₂, hδ₂, hgW⟩ := hg_pre
        refine ⟨Metric.ball t (min δ₁ δ₂), ?_, Metric.isOpen_ball, Metric.mem_ball_self (lt_min hδ₁ hδ₂)⟩
        intro s hs hsI
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hfs : f s ∈ W := hfW s hsI (lt_of_lt_of_le hs (min_le_left _ _))
        have hgs : g s ∈ W := hgW s hsI (lt_of_lt_of_le hs (min_le_right _ _))
        rcases (hfib (f s) (g s)).mp ((hπf s hsI).trans (hπg s hsI).symm) with heq | hιeq
        · exact heq
        · exfalso
          exact Set.disjoint_left.mp hdisj hfs (by rw [hιeq]; exact ⟨g s, hgs, rfl⟩)
    have hB_open : ∃ V : Set ℝ, IsOpen V ∧ I ∩ V = B := by
      refine ⟨interior {t | t ∈ I → f t = ι (g t)}, isOpen_interior, ?_⟩
      ext t; constructor
      · rintro ⟨htI, htInt⟩; exact ⟨htI, interior_subset htInt htI⟩
      · rintro ⟨htI, hfg⟩
        refine ⟨htI, mem_interior.mpr ?_⟩
        obtain ⟨W, _, hWopen, hftW, hdisj, _, _, _, _⟩ := hlocal (f t)
        have hf_pre : ∃ δ₁ > 0, ∀ s ∈ I, |s - t| < δ₁ → f s ∈ W := by
          have := (hf t htI).preimage_mem_nhdsWithin (hWopen.mem_nhds hftW)
          rw [Metric.mem_nhdsWithin_iff] at this
          obtain ⟨δ₁, hδ₁, hsub⟩ := this
          exact ⟨δ₁, hδ₁, fun s hs hlt => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩
        have hg_pre : ∃ δ₂ > 0, ∀ s ∈ I, |s - t| < δ₂ → ι (g s) ∈ W := by
          have hgtW : ι (g t) ∈ W := by rwa [← hfg]
          have hιg : ContinuousOn (ι ∘ g) I := hι.comp_continuousOn hg
          have := (hιg t htI).preimage_mem_nhdsWithin (hWopen.mem_nhds hgtW)
          rw [Metric.mem_nhdsWithin_iff] at this
          obtain ⟨δ₂, hδ₂, hsub⟩ := this
          exact ⟨δ₂, hδ₂, fun s hs hlt => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩⟩
        obtain ⟨δ₁, hδ₁, hfW⟩ := hf_pre
        obtain ⟨δ₂, hδ₂, hgW⟩ := hg_pre
        refine ⟨Metric.ball t (min δ₁ δ₂), ?_, Metric.isOpen_ball, Metric.mem_ball_self (lt_min hδ₁ hδ₂)⟩
        intro s hs hsI
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hfs : f s ∈ W := hfW s hsI (lt_of_lt_of_le hs (min_le_left _ _))
        have hιgs : ι (g s) ∈ W := hgW s hsI (lt_of_lt_of_le hs (min_le_right _ _))
        rcases (hfib (f s) (g s)).mp ((hπf s hsI).trans (hπg s hsI).symm) with heq | hιeq
        · exfalso
          have hgs_in : g s ∈ ι '' W := ⟨ι (g s), hιgs, hι_inv (g s)⟩
          exact Set.disjoint_left.mp hdisj (heq ▸ hfs) hgs_in
        · exact hιeq
    obtain ⟨U, hUopen, hIU⟩ := hA_open
    obtain ⟨V, hVopen, hIV⟩ := hB_open
    have hdisj_UV : I ∩ (U ∩ V) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨htI, htU, htV⟩
      have h1 : f t = g t := (hIU.subset ⟨htI, htU⟩).2
      have h2 : f t = ι (g t) := (hIV.subset ⟨htI, htV⟩).2
      exact hι_free (g t) (h2.symm.trans h1)
    have hIsub : I ⊆ U ∪ V := fun t ht =>
      (hcov ht).elim (fun h => Or.inl (hIU.symm.subset h).2) (fun h => Or.inr (hIV.symm.subset h).2)
    have hIU_ne : (I ∩ U).Nonempty := ⟨t₀, by rw [hIU]; exact ⟨ht₀, h0⟩⟩
    have hIV_empty : ¬ (I ∩ V).Nonempty := fun hne => by
      have h := hI U V hUopen hVopen hIsub hIU_ne hne
      rw [hdisj_UV] at h
      exact Set.not_nonempty_empty h
    intro t ht
    rcases hIsub ht with htU | htV
    · exact (hIU.subset ⟨ht, htU⟩).2
    · exact absurd ⟨t, ht, htV⟩ hIV_empty
  -- Helper: lift any continuous path on `[a, b]` starting at `x_a` with `π x_a = γ a`:
  have hlift_Icc_gen : ∀ (a b : ℝ) (hab : a ≤ b) (xa : X) (_hxa : π xa = γ a),
      ∃ f : ℝ → X, ContinuousOn f (Icc a b) ∧ f a = xa ∧ ∀ t ∈ Icc a b, π (f t) = γ t := by
    intro a b hab xa hxa
    -- Cover `[a, b]` by preimages of evenly covered `π '' W`:
    have hcov : ∀ t ∈ Icc a b, ∃ (W : Set X) (s : Y → X),
        IsOpen W ∧ Disjoint W (ι '' W) ∧ IsOpen (π '' W) ∧
        ContinuousOn s (π '' W) ∧ (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) ∧
        (∀ w ∈ W, s (π w) = w) ∧ γ t ∈ π '' W := by
      intro t _
      obtain ⟨x, hx⟩ := hsurj (γ t)
      obtain ⟨W, s, hWopen, hxW, hdisj, hπW, hs_cont, hs_prop, hs_inv⟩ := hlocal x
      exact ⟨W, s, hWopen, hdisj, hπW, hs_cont, hs_prop, hs_inv, ⟨x, hxW, hx⟩⟩
    let U : Icc a b → Set ℝ := fun t => γ ⁻¹' (π '' Classical.choose (hcov t.1 t.2))
    have hUopen : ∀ t : Icc a b, IsOpen (U t) := fun t =>
      (Classical.choose_spec (Classical.choose_spec (hcov t.1 t.2))).2.2.1.preimage hγ
    have hUcov : Icc a b ⊆ ⋃ t : Icc a b, U t := fun t ht =>
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, (Classical.choose_spec (Classical.choose_spec (hcov t ht))).2.2.2.2.2.2⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUopen hUcov
    -- Choose `N : ℕ` with `N > 0` and `(b - a) / N < δ`:
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    set M := N + 1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hstep_lt : (b - a) / M < δ := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : (b - a) / δ < (M : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
    -- Define grid points `t_k = a + k * (b - a) / M` and build lift by induction on `k ≤ M`:
    let tk : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / M)
    have htk_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → tk k₁ ≤ tk k₂ := by
      intro k₁ k₂ hle
      dsimp only [tk]
      have hnn : 0 ≤ (b - a) / M := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hM_pos)
      gcongr
    have htk_mem : ∀ k : ℕ, k ≤ M → tk k ∈ Icc a b := by
      intro k hk
      constructor
      · have := htk_mono 0 k (Nat.zero_le k); simpa [tk] using this
      · have := htk_mono k M hk
        have hM_eq : tk M = b := by
          dsimp only [tk]; field_simp [ne_of_gt hM_pos]; ring
        rwa [hM_eq] at this
    -- On each subinterval `[tk k, tk (k+1)]` (`k < M`), we can lift from any starting point `xk`:
    have hstep_lift : ∀ (k : ℕ) (_hk : k < M) (xk : X) (_hxk : π xk = γ (tk k)),
        ∃ g : ℝ → X, ContinuousOn g (Icc (tk k) (tk (k + 1))) ∧ g (tk k) = xk ∧
          ∀ t ∈ Icc (tk k) (tk (k + 1)), π (g t) = γ t := by
      intro k hk xk hxk
      have hsub : Icc (tk k) (tk (k + 1)) ⊆ Metric.ball (tk k) δ := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hdiff : tk (k + 1) - tk k = (b - a) / M := by
          dsimp only [tk]; push_cast; ring
        linarith [ht.2]
      obtain ⟨c, hc⟩ := hleb (tk k) (htk_mem k (le_of_lt hk))
      set W := Classical.choose (hcov c.1 c.2)
      set s := Classical.choose (Classical.choose_spec (hcov c.1 c.2))
      have hspec := Classical.choose_spec (Classical.choose_spec (hcov c.1 c.2))
      have hγ_in : ∀ t ∈ Icc (tk k) (tk (k + 1)), γ t ∈ π '' W := fun t ht => hc (hsub ht)
      have hs0_fib := (hfib xk (s (γ (tk k)))).mp
        (hxk.trans (hspec.2.2.2.2.1 (γ (tk k)) (hγ_in (tk k) ⟨le_rfl, htk_mono k (k + 1) (Nat.le_succ k)⟩)).2.symm)
      rcases hs0_fib with heq | hιeq
      · refine ⟨s ∘ γ, hspec.2.2.2.1.comp hγ.continuousOn hγ_in, heq.symm,
          fun t ht => (hspec.2.2.2.2.1 (γ t) (hγ_in t ht)).2⟩
      · refine ⟨ι ∘ s ∘ γ, (hι.comp_continuousOn (hspec.2.2.2.1.comp hγ.continuousOn hγ_in)),
          hιeq.symm, fun t ht => ?_⟩
        have h1 : π (ι (s (γ t))) = π (s (γ t)) :=
          (hfib _ _).mpr (Or.inr rfl)
        exact h1.trans (hspec.2.2.2.2.1 (γ t) (hγ_in t ht)).2
    -- Induction on `k ≤ M` to glue lifts onto `[a, tk k]`:
    have hind : ∀ k : ℕ, k ≤ M →
        ∃ f : ℝ → X, ContinuousOn f (Icc a (tk k)) ∧ f a = xa ∧
          ∀ t ∈ Icc a (tk k), π (f t) = γ t := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : tk 0 = a := by simp [tk]
        rw [h0]
        refine ⟨fun _ => xa, continuousOn_const, rfl, fun t ht => ?_⟩
        have : t = a := le_antisymm ht.2 ht.1
        rw [this, hxa]
      | succ k ih =>
        intro hk
        obtain ⟨f, hf_cont, hfa, hfπ⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨g, hg_cont, hgk, hgπ⟩ :=
          hstep_lift k (Nat.lt_of_succ_le hk) (f (tk k)) (hfπ (tk k) ⟨(htk_mem k (Nat.le_of_succ_le hk)).1, le_rfl⟩)
        let fg : ℝ → X := fun t => if t ≤ tk k then f t else g t
        have hfg_cont : ContinuousOn fg (Icc a (tk (k + 1))) := by
          have hsub : Icc a (tk (k + 1)) = Icc a (tk k) ∪ Icc (tk k) (tk (k + 1)) :=
            (Set.Icc_union_Icc_eq_Icc (htk_mem k (Nat.le_of_succ_le hk)).1
              (htk_mono k (k + 1) (Nat.le_succ k))).symm
          rw [hsub]
          have h1 : ContinuousOn fg (Icc a (tk k)) :=
            hf_cont.congr fun t ht => by simp [fg, ht.2]
          have h2 : ContinuousOn fg (Icc (tk k) (tk (k + 1))) :=
            hg_cont.congr fun t ht => by
              by_cases hle : t ≤ tk k
              · have heq : t = tk k := le_antisymm hle ht.1
                simp [fg, heq, hgk]
              · simp [fg, hle]
          exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        refine ⟨fg, hfg_cont, ?_, ?_⟩
        · simp [fg, (htk_mem k (Nat.le_of_succ_le hk)).1, hfa]
        · intro t ht
          by_cases hle : t ≤ tk k
          · simp only [fg, hle, ↓reduceIte]; exact hfπ t ⟨ht.1, hle⟩
          · simp only [fg, hle, ↓reduceIte]; exact hgπ t ⟨le_of_not_ge hle, ht.2⟩
    obtain ⟨f, hf_cont, hfa, hfπ⟩ := hind M le_rfl
    have hM_eq : tk M = b := by dsimp only [tk]; field_simp [ne_of_gt hM_pos]; ring
    rw [hM_eq] at hf_cont hfπ
    exact ⟨f, hf_cont, hfa, hfπ⟩
  -- Symmetric lift on every `[-R, R]` (`R : ℕ`):
  have hlift_sym : ∀ R : ℕ, ∃ f : ℝ → X,
      ContinuousOn f (Icc (-(R : ℝ)) (R : ℝ)) ∧ f 0 = x₀ ∧
      ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ), π (f t) = γ t := by
    intro R
    obtain ⟨fp, hfp_cont, hfp0, hfpπ⟩ := hlift_Icc_gen 0 R (Nat.cast_nonneg R) x₀ hx₀
    -- For negative side, apply `hlift_Icc_gen` to `γ ∘ Neg.neg`? Even easier: reverse `t ↦ -t`!
    -- Or build lift on `[0, R]` for `γ' t = γ (-t)` using the same construction!
    -- Actually `hlift_Icc_gen` used `γ` fixed, so just find `x_neg` at `-R`? Wait: we don't know `f(-R)` yet!
    -- Instead, lift `γ (-t)` by applying the same `hlift_Icc_gen`? We can parameterize `hlift_Icc_gen` or
    -- observe `Icc (-R) 0`: do `k` steps backwards from `0` to `-R`!
    have hcov_neg : ∀ t ∈ Icc (-(R : ℝ)) 0, ∃ (W : Set X) (s : Y → X),
        IsOpen W ∧ Disjoint W (ι '' W) ∧ IsOpen (π '' W) ∧
        ContinuousOn s (π '' W) ∧ (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) ∧
        (∀ w ∈ W, s (π w) = w) ∧ γ t ∈ π '' W := by
      intro t _
      obtain ⟨x, hx⟩ := hsurj (γ t)
      obtain ⟨W, s, hWopen, hxW, hdisj, hπW, hs_cont, hs_prop, hs_inv⟩ := hlocal x
      exact ⟨W, s, hWopen, hdisj, hπW, hs_cont, hs_prop, hs_inv, ⟨x, hxW, hx⟩⟩
    let U : Icc (-(R : ℝ)) 0 → Set ℝ := fun t => γ ⁻¹' (π '' Classical.choose (hcov_neg t.1 t.2))
    have hUopen : ∀ t : Icc (-(R : ℝ)) 0, IsOpen (U t) := fun t =>
      (Classical.choose_spec (Classical.choose_spec (hcov_neg t.1 t.2))).2.2.1.preimage hγ
    have hUcov : Icc (-(R : ℝ)) 0 ⊆ ⋃ t : Icc (-(R : ℝ)) 0, U t := fun t ht =>
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, (Classical.choose_spec (Classical.choose_spec (hcov_neg t ht))).2.2.2.2.2.2⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUopen hUcov
    obtain ⟨N, hN⟩ := exists_nat_gt ((R : ℝ) / δ)
    set M := N + 1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hstep_lt : (R : ℝ) / M < δ := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : (R : ℝ) / δ < (M : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
    let sk : ℕ → ℝ := fun k => -((k : ℝ) * ((R : ℝ) / M))
    have hsk_anti : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → sk k₂ ≤ sk k₁ := by
      intro k₁ k₂ hle; dsimp only [sk]; apply neg_le_neg
      have hnn : 0 ≤ (R : ℝ) / M := div_nonneg (Nat.cast_nonneg R) (le_of_lt hM_pos)
      gcongr
    have hsk_mem : ∀ k : ℕ, k ≤ M → sk k ∈ Icc (-(R : ℝ)) 0 := by
      intro k hk
      constructor
      · have := hsk_anti k M hk
        have hM_eq : sk M = -(R : ℝ) := by dsimp only [sk]; field_simp [ne_of_gt hM_pos]
        rwa [hM_eq] at this
      · have := hsk_anti 0 k (Nat.zero_le k); simpa [sk] using this
    have hstep_neg : ∀ (k : ℕ) (_hk : k < M) (xk : X) (_hxk : π xk = γ (sk k)),
        ∃ g : ℝ → X, ContinuousOn g (Icc (sk (k + 1)) (sk k)) ∧ g (sk k) = xk ∧
          ∀ t ∈ Icc (sk (k + 1)) (sk k), π (g t) = γ t := by
      intro k hk xk hxk
      have hsub : Icc (sk (k + 1)) (sk k) ⊆ Metric.ball (sk k) δ := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
        have hdiff : sk k - sk (k + 1) = (R : ℝ) / M := by dsimp only [sk]; push_cast; ring
        linarith [ht.1]
      obtain ⟨c, hc⟩ := hleb (sk k) (hsk_mem k (le_of_lt hk))
      set W := Classical.choose (hcov_neg c.1 c.2)
      set s := Classical.choose (Classical.choose_spec (hcov_neg c.1 c.2))
      have hspec := Classical.choose_spec (Classical.choose_spec (hcov_neg c.1 c.2))
      have hγ_in : ∀ t ∈ Icc (sk (k + 1)) (sk k), γ t ∈ π '' W := fun t ht => hc (hsub ht)
      have hs0_fib := (hfib xk (s (γ (sk k)))).mp
        (hxk.trans (hspec.2.2.2.2.1 (γ (sk k)) (hγ_in (sk k) ⟨hsk_anti k (k + 1) (Nat.le_succ k), le_rfl⟩)).2.symm)
      rcases hs0_fib with heq | hιeq
      · refine ⟨s ∘ γ, hspec.2.2.2.1.comp hγ.continuousOn hγ_in, heq.symm,
          fun t ht => (hspec.2.2.2.2.1 (γ t) (hγ_in t ht)).2⟩
      · refine ⟨ι ∘ s ∘ γ, hι.comp_continuousOn (hspec.2.2.2.1.comp hγ.continuousOn hγ_in),
          hιeq.symm, fun t ht => ((hfib _ _).mpr (Or.inr rfl)).trans (hspec.2.2.2.2.1 (γ t) (hγ_in t ht)).2⟩
    have hind_neg : ∀ k : ℕ, k ≤ M →
        ∃ f : ℝ → X, ContinuousOn f (Icc (sk k) 0) ∧ f 0 = x₀ ∧
          ∀ t ∈ Icc (sk k) 0, π (f t) = γ t := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : sk 0 = 0 := by simp [sk]
        rw [h0]
        refine ⟨fun _ => x₀, continuousOn_const, rfl, fun t ht => ?_⟩
        have : t = 0 := le_antisymm ht.2 ht.1
        rw [this, hx₀]
      | succ k ih =>
        intro hk
        obtain ⟨f, hf_cont, hf0, hfπ⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨g, hg_cont, hgk, hgπ⟩ :=
          hstep_neg k (Nat.lt_of_succ_le hk) (f (sk k)) (hfπ (sk k) ⟨le_rfl, (hsk_mem k (Nat.le_of_succ_le hk)).2⟩)
        let fg : ℝ → X := fun t => if sk k ≤ t then f t else g t
        have hfg_cont : ContinuousOn fg (Icc (sk (k + 1)) 0) := by
          have hsub : Icc (sk (k + 1)) 0 = Icc (sk (k + 1)) (sk k) ∪ Icc (sk k) 0 :=
            (Set.Icc_union_Icc_eq_Icc (hsk_anti k (k + 1) (Nat.le_succ k))
              (hsk_mem k (Nat.le_of_succ_le hk)).2).symm
          rw [hsub]
          have h1 : ContinuousOn fg (Icc (sk (k + 1)) (sk k)) :=
            hg_cont.congr fun t ht => by
              by_cases hge : sk k ≤ t
              · have heq : t = sk k := le_antisymm ht.2 hge
                simp [fg, heq, hgk]
              · simp [fg, hge]
          have h2 : ContinuousOn fg (Icc (sk k) 0) :=
            hf_cont.congr fun t ht => by simp [fg, ht.1]
          exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        refine ⟨fg, hfg_cont, ?_, ?_⟩
        · simp [fg, (hsk_mem k (Nat.le_of_succ_le hk)).2, hf0]
        · intro t ht
          by_cases hge : sk k ≤ t
          · simp only [fg, hge, ↓reduceIte]; exact hfπ t ⟨hge, ht.2⟩
          · simp only [fg, hge, ↓reduceIte]; exact hgπ t ⟨ht.1, le_of_not_ge hge⟩
    obtain ⟨fn, hfn_cont, hfn0, hfnπ⟩ := hind_neg M le_rfl
    have hM_eq : sk M = -(R : ℝ) := by dsimp only [sk]; field_simp [ne_of_gt hM_pos]
    rw [hM_eq] at hfn_cont hfnπ
    -- Glue `fn` on `[-R, 0]` and `fp` on `[0, R]`:
    let f : ℝ → X := fun t => if 0 ≤ t then fp t else fn t
    have hf_cont : ContinuousOn f (Icc (-(R : ℝ)) (R : ℝ)) := by
      have hsub : Icc (-(R : ℝ)) (R : ℝ) = Icc (-(R : ℝ)) 0 ∪ Icc 0 (R : ℝ) :=
        (Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr (Nat.cast_nonneg R)) (Nat.cast_nonneg R)).symm
      rw [hsub]
      have h1 : ContinuousOn f (Icc (-(R : ℝ)) 0) :=
        hfn_cont.congr fun t ht => by
          by_cases h0 : 0 ≤ t
          · have heq : t = 0 := le_antisymm ht.2 h0
            simp [f, heq, hfp0, hfn0]
          · simp [f, h0]
      have h2 : ContinuousOn f (Icc 0 (R : ℝ)) :=
        hfp_cont.congr fun t ht => by simp [f, ht.1]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    refine ⟨f, hf_cont, by simp [f, hfp0], fun t ht => ?_⟩
    by_cases h0 : 0 ≤ t
    · simp only [f, h0, ↓reduceIte]; exact hfpπ t ⟨h0, ht.2⟩
    · simp only [f, h0, ↓reduceIte]; exact hfnπ t ⟨ht.1, le_of_not_ge h0⟩
  -- Assemble the global lift `γ_up : ℝ → X` using `R = ⌈|t|⌉₊ + 1` and uniqueness `huniq`:
  let fR : ℕ → ℝ → X := fun R => Classical.choose (hlift_sym R)
  have hfR_spec : ∀ R : ℕ, ContinuousOn (fR R) (Icc (-(R : ℝ)) (R : ℝ)) ∧ fR R 0 = x₀ ∧
      ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ), π (fR R t) = γ t :=
    fun R => Classical.choose_spec (hlift_sym R)
  have hfR_agree : ∀ (R₁ R₂ : ℕ) (t : ℝ), R₁ ≤ R₂ → t ∈ Icc (-(R₁ : ℝ)) (R₁ : ℝ) → fR R₁ t = fR R₂ t := by
    intro R₁ R₂ t hle ht
    have hsub : Icc (-(R₁ : ℝ)) (R₁ : ℝ) ⊆ Icc (-(R₂ : ℝ)) (R₂ : ℝ) :=
      Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hle)) (Nat.cast_le.mpr hle)
    exact huniq (Icc (-(R₁ : ℝ)) (R₁ : ℝ)) isPreconnected_Icc 0
      ⟨neg_nonpos.mpr (Nat.cast_nonneg R₁), Nat.cast_nonneg R₁⟩
      (fR R₁) (fR R₂) (hfR_spec R₁).1 ((hfR_spec R₂).1.mono hsub)
      (hfR_spec R₁).2.2 (fun u hu => (hfR_spec R₂).2.2 u (hsub hu))
      ((hfR_spec R₁).2.1.trans (hfR_spec R₂).2.1.symm) t ht
  let γ_up : ℝ → X := fun t => fR (Nat.ceil |t| + 1) t
  have hγ_up_eq : ∀ R : ℕ, ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ), γ_up t = fR R t := by
    intro R t ht
    set R' := Nat.ceil |t| + 1
    have ht' : t ∈ Icc (-(R' : ℝ)) (R' : ℝ) := by
      have habs : |t| ≤ (R' : ℝ) := le_trans (Nat.le_ceil |t|) (by exact_mod_cast Nat.le_succ _)
      exact abs_le.mp habs
    rcases le_total R' R with hle | hle
    · exact hfR_agree R' R t hle ht'
    · exact (hfR_agree R R' t hle ht).symm
  refine ⟨γ_up, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    set R := Nat.ceil |t| + 1
    have ht_open : t ∈ Ioo (-(R : ℝ)) (R : ℝ) := by
      have habs : |t| < (R : ℝ) := lt_of_le_of_lt (Nat.le_ceil |t|) (by exact_mod_cast Nat.lt_succ_self _)
      exact abs_lt.mp habs
    have hcont_at : ContinuousAt (fR R) t :=
      ((hfR_spec R).1.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht_open)
    refine hcont_at.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_open] with u hu
    exact (hγ_up_eq R u (Ioo_subset_Icc_self hu)).symm
  · have h0 : (0 : ℝ) ∈ Icc (-(0 : ℕ) : ℝ) (0 : ℕ) := by simp
    rw [hγ_up_eq 0 0 h0, (hfR_spec 0).2.1]
  · intro t
    set R := Nat.ceil |t| + 1
    have ht : t ∈ Icc (-(R : ℝ)) (R : ℝ) :=
      abs_le.mp (le_trans (Nat.le_ceil |t|) (by exact_mod_cast Nat.le_succ _))
    rw [hγ_up_eq R t ht]
    exact (hfR_spec R).2.2 t ht

/-- **Section 2 (Positive direction for `ℝP²`):**
Lifting any jointly real analytic family on `ℝP²` through the 2-sheeted real analytic
covering `S² → ℝP²` transfers Corollary 1.1 (`SphereGlobalFiniteness S2`) to `ℝP²`. -/
theorem theorem_sec2_rp2_uniform_finiteness_proof
    (S2 RP2 : RealAnalyticSurface)
    (hRP2 : IsStandardRP2 S2 RP2)
    (hSphere : SphereGlobalFiniteness S2) :
    HasUniformFiniteness RP2 := by
  rcases hRP2 with ⟨hS2_std, π, ι, hπ_cont, hι_cont, hπ_surj, hι_inv, hι_free, hfib, hloc⟩
  have hS2_uf : HasUniformFiniteness S2 := hSphere hS2_std
  intro m P _ F
  -- Extract local analytic section data around every `x : S2.carrier`:
  let chData (x : S2.carrier) := hloc x
  -- Build the lifted analytic family `F_up : AnalyticVectorFieldFamily P S2`:
  -- For any `i : S2.idx` and `u ∈ S2.target i`, at `x = S2.invFun i u`, pick local section `s`
  -- and chart `j` around `π x`; define `F_up.localVec α i (a, u)` as the pullback of
  -- `F.localVec α j (a, RP2.toFun j (π x))` through `S2.toFun i ∘ s ∘ RP2.invFun j`.
  have hloc_any : ∀ (i : S2.idx) (u : Fin 2 → ℝ), u ∈ S2.target i →
      ∃ (j : RP2.idx) (W : Set S2.carrier) (s : RP2.carrier → S2.carrier),
        IsOpen W ∧ S2.invFun i u ∈ W ∧ W ⊆ S2.dom i ∧ Disjoint W (ι '' W) ∧
        IsOpen (π '' W) ∧ π '' W ⊆ RP2.dom j ∧
        ContinuousOn s (π '' W) ∧
        (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) ∧
        (∀ w ∈ W, s (π w) = w) ∧
        AnalyticOnNhd ℝ (fun z => RP2.toFun j (π (S2.invFun i z)))
          (S2.target i ∩ S2.invFun i ⁻¹' W) ∧
        AnalyticOnNhd ℝ (fun v => S2.toFun i (s (RP2.invFun j v)))
          (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W)) := by
    intro i u hu
    set x := S2.invFun i u
    obtain ⟨i₀, j, hi₀, hj, hπ_an, W₀, s, hW₀_open, hxW₀, hW₀_sub, hdisj₀, hπW₀_open,
      hπW₀_sub, hs_cont, hs_prop, hs_inv, hs_an⟩ := hloc x
    -- Shrink `W₀` to `W := W₀ ∩ S2.dom i` (open, contains `x`, still disjoint from `ι '' W`):
    let W := W₀ ∩ S2.dom i
    have hW_open : IsOpen W := hW₀_open.inter (S2.dom_open i)
    have hxW : x ∈ W := ⟨hxW₀, S2.mapsTo_invFun i hu⟩
    have hW_sub_i : W ⊆ S2.dom i := Set.inter_subset_right
    have hW_sub_0 : W ⊆ W₀ := Set.inter_subset_left
    have hdisj : Disjoint W (ι '' W) :=
      hdisj₀.mono hW_sub_0 (Set.image_mono hW_sub_0)
    -- `π '' W = (π '' W₀) ∩ s ⁻¹' W` is open because `s` is continuous on open `π '' W₀`:
    have hπW_eq : π '' W = (π '' W₀) ∩ s ⁻¹' W := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw.1, rfl⟩, by change s (π w) ∈ W; rw [hs_inv w hw.1]; exact hw⟩
      · rintro ⟨hy0, hsy⟩
        exact ⟨s y, hsy, (hs_prop y hy0).2⟩
    have hπW_open : IsOpen (π '' W) := by
      rw [hπW_eq]
      exact hs_cont.isOpen_inter_preimage hπW₀_open hW_open
    have hπW_sub : π '' W ⊆ RP2.dom j := (Set.image_mono hW_sub_0).trans hπW₀_sub
    refine ⟨j, W, s, hW_open, hxW, hW_sub_i, hdisj, hπW_open, hπW_sub,
      hs_cont.mono (Set.image_mono hW_sub_0),
      fun y hy => ⟨(hπW_eq.subset hy).2, (hs_prop y (Set.image_mono hW_sub_0 hy)).2⟩,
      fun w hw => hs_inv w hw.1, ?_, ?_⟩
    · intro z hz
      have hz_dom : z ∈ S2.transDom i i₀ := ⟨hz.1, hW₀_sub hz.2.1⟩
      have hcomp : AnalyticAt ℝ (fun v => RP2.toFun j (π (S2.invFun i₀ (S2.trans i i₀ v)))) z :=
        (hπ_an _ (S2.trans_mem_target hz_dom)).comp (S2.trans_analytic i i₀ z hz_dom)
      refine hcomp.congr ?_
      filter_upwards [(S2.transDom_open i i₀).mem_nhds hz_dom] with v hv
      simp only [RealAnalyticManifold.trans]
      rw [S2.left_inv i₀ hv.2]
    · intro v hv
      have hv0 : v ∈ RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W₀) :=
        ⟨hv.1, Set.image_mono hW_sub_0 hv.2⟩
      have hdom : S2.toFun i₀ (s (RP2.invFun j v)) ∈ S2.transDom i₀ i := by
        have hs_in_W : s (RP2.invFun j v) ∈ W := (hπW_eq.subset hv.2).2
        refine ⟨S2.mapsTo_toFun i₀ (hW₀_sub hs_in_W.1), ?_⟩
        change S2.invFun i₀ (S2.toFun i₀ (s (RP2.invFun j v))) ∈ S2.dom i
        rw [S2.left_inv i₀ (hW₀_sub hs_in_W.1)]
        exact hs_in_W.2
      have hcomp : AnalyticAt ℝ (fun w => S2.trans i₀ i (S2.toFun i₀ (s (RP2.invFun j w)))) v :=
        AnalyticAt.comp (g := S2.trans i₀ i) (f := fun w => S2.toFun i₀ (s (RP2.invFun j w)))
          (S2.trans_analytic i₀ i _ hdom) (hs_an v hv0)
      refine hcomp.congr ?_
      have hopen_v : IsOpen (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W)) :=
        (RP2.invFun_cont j).isOpen_inter_preimage (RP2.target_open j) hπW_open
      filter_upwards [hopen_v.mem_nhds hv] with w hw
      simp only [RealAnalyticManifold.trans]
      have hsw : s (RP2.invFun j w) ∈ W := (hπW_eq.subset hw.2).2
      rw [S2.left_inv i₀ (hW₀_sub hsw.1)]
  -- Helper: pullback formula is independent of the choice of `(j, W, s)`!
  have hpull_indep : ∀ (α : P.idx) (i : S2.idx) (a : Fin m → ℝ) (u : Fin 2 → ℝ)
      (_ha : a ∈ P.target α) (_hu : u ∈ S2.target i)
      (j₁ j₂ : RP2.idx) (W₁ W₂ : Set S2.carrier) (s₁ s₂ : RP2.carrier → S2.carrier),
      IsOpen W₁ → S2.invFun i u ∈ W₁ → W₁ ⊆ S2.dom i →
      IsOpen (π '' W₁) → π '' W₁ ⊆ RP2.dom j₁ →
      (∀ y ∈ π '' W₁, s₁ y ∈ W₁ ∧ π (s₁ y) = y) → (∀ w ∈ W₁, s₁ (π w) = w) →
      AnalyticOnNhd ℝ (fun v => S2.toFun i (s₁ (RP2.invFun j₁ v)))
        (RP2.target j₁ ∩ RP2.invFun j₁ ⁻¹' (π '' W₁)) →
      IsOpen W₂ → S2.invFun i u ∈ W₂ → W₂ ⊆ S2.dom i →
      IsOpen (π '' W₂) → π '' W₂ ⊆ RP2.dom j₂ →
      (∀ y ∈ π '' W₂, s₂ y ∈ W₂ ∧ π (s₂ y) = y) → (∀ w ∈ W₂, s₂ (π w) = w) →
      AnalyticOnNhd ℝ (fun v => S2.toFun i (s₂ (RP2.invFun j₂ v)))
        (RP2.target j₂ ∩ RP2.invFun j₂ ⁻¹' (π '' W₂)) →
      fderiv ℝ (fun v => S2.toFun i (s₁ (RP2.invFun j₁ v))) (RP2.toFun j₁ (π (S2.invFun i u)))
        (F.localVec α j₁ (a, RP2.toFun j₁ (π (S2.invFun i u)))) =
      fderiv ℝ (fun v => S2.toFun i (s₂ (RP2.invFun j₂ v))) (RP2.toFun j₂ (π (S2.invFun i u)))
        (F.localVec α j₂ (a, RP2.toFun j₂ (π (S2.invFun i u)))) := by
    intro α i a u ha hu j₁ j₂ W₁ W₂ s₁ s₂ hW₁ hxW₁ _ hπW₁ hπW₁_sub hs₁_p hs₁_i hs₁_an
      hW₂ hxW₂ _ hπW₂ hπW₂_sub hs₂_p hs₂_i hs₂_an
    set x := S2.invFun i u
    set v₁ := RP2.toFun j₁ (π x)
    set v₂ := RP2.toFun j₂ (π x)
    have hπx1 : π x ∈ RP2.dom j₁ := hπW₁_sub ⟨x, hxW₁, rfl⟩
    have hπx2 : π x ∈ RP2.dom j₂ := hπW₂_sub ⟨x, hxW₂, rfl⟩
    have hv1_dom : v₁ ∈ RP2.transDom j₁ j₂ := by
      refine ⟨RP2.mapsTo_toFun j₁ hπx1, ?_⟩
      change RP2.invFun j₁ v₁ ∈ RP2.dom j₂
      rw [RP2.left_inv j₁ hπx1]; exact hπx2
    have hv2_eq : v₂ = RP2.trans j₁ j₂ v₁ := by
      unfold RealAnalyticManifold.trans; rw [RP2.left_inv j₁ hπx1]
    have hv2_in : v₂ ∈ RP2.target j₂ ∩ RP2.invFun j₂ ⁻¹' (π '' W₂) := by
      refine ⟨RP2.mapsTo_toFun j₂ hπx2, ?_⟩
      change RP2.invFun j₂ v₂ ∈ π '' W₂
      rw [RP2.left_inv j₂ hπx2]; exact ⟨x, hxW₂, rfl⟩
    -- On a neighborhood of `v₁`, `s₂ (RP2.invFun j₂ (RP2.trans j₁ j₂ v)) = s₁ (RP2.invFun j₁ v)`!
    -- Why? On `W₁ ∩ W₂`, `s₁` and `s₂` agree on `π '' (W₁ ∩ W₂)`!
    have hU_open : IsOpen (π '' (W₁ ∩ W₂)) := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      rcases hy with ⟨w, hw, rfl⟩
      have hvy : RP2.toFun j₁ (π w) ∈ RP2.target j₁ ∩ RP2.invFun j₁ ⁻¹' (π '' W₁) := by
        refine ⟨RP2.mapsTo_toFun j₁ (hπW₁_sub ⟨w, hw.1, rfl⟩), ?_⟩
        change RP2.invFun j₁ (RP2.toFun j₁ (π w)) ∈ π '' W₁
        rw [RP2.left_inv j₁ (hπW₁_sub ⟨w, hw.1, rfl⟩)]; exact ⟨w, hw.1, rfl⟩
      have hcont_s1 : ContinuousAt (fun z => S2.invFun i (S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ z))))) (π w) := by
        have hc1 : ContinuousAt (RP2.toFun j₁) (π w) :=
          (RP2.toFun_cont j₁ _ (hπW₁_sub ⟨w, hw.1, rfl⟩)).continuousAt
            ((RP2.dom_open j₁).mem_nhds (hπW₁_sub ⟨w, hw.1, rfl⟩))
        have hc2 : ContinuousAt (fun v => S2.toFun i (s₁ (RP2.invFun j₁ v))) (RP2.toFun j₁ (π w)) :=
          (hs₁_an _ hvy).continuousAt
        have hval_in : S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ (π w)))) ∈ S2.target i := by
          rw [RP2.left_inv j₁ (hπW₁_sub ⟨w, hw.1, rfl⟩), hs₁_i w hw.1]
          exact S2.mapsTo_toFun i (‹W₁ ⊆ S2.dom i› hw.1)
        have hc3 : ContinuousAt (S2.invFun i) (S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ (π w))))) :=
          (S2.invFun_cont i _ hval_in).continuousAt ((S2.target_open i).mem_nhds hval_in)
        have hc21 : ContinuousAt (fun z => S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ z)))) (π w) :=
          ContinuousAt.comp (g := fun v => S2.toFun i (s₁ (RP2.invFun j₁ v))) hc2 hc1
        exact ContinuousAt.comp (g := S2.invFun i) hc3 hc21
      have hval_eq : S2.invFun i (S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ (π w))))) = w := by
        rw [RP2.left_inv j₁ (hπW₁_sub ⟨w, hw.1, rfl⟩), hs₁_i w hw.1, S2.left_inv i (‹W₁ ⊆ S2.dom i› hw.1)]
      have hpre := hcont_s1.preimage_mem_nhds ((hW₁.inter hW₂).mem_nhds (by rwa [hval_eq]))
      filter_upwards [Filter.inter_mem (hπW₁.mem_nhds ⟨w, hw.1, rfl⟩) hpre] with y' ⟨hy'1, hy'2⟩
      have hs1_eq : S2.invFun i (S2.toFun i (s₁ (RP2.invFun j₁ (RP2.toFun j₁ y')))) = s₁ y' := by
        rw [RP2.left_inv j₁ (hπW₁_sub hy'1), S2.left_inv i (‹W₁ ⊆ S2.dom i› (hs₁_p y' hy'1).1)]
      rw [Set.mem_preimage, hs1_eq] at hy'2
      exact ⟨s₁ y', hy'2, (hs₁_p y' hy'1).2⟩
    have hv1_U : v₁ ∈ RP2.target j₁ ∩ RP2.invFun j₁ ⁻¹' (π '' (W₁ ∩ W₂)) := by
      refine ⟨RP2.mapsTo_toFun j₁ hπx1, ?_⟩
      change RP2.invFun j₁ v₁ ∈ π '' (W₁ ∩ W₂)
      rw [RP2.left_inv j₁ hπx1]; exact ⟨x, ⟨hxW₁, hxW₂⟩, rfl⟩
    have hopen_v1 : IsOpen (RP2.target j₁ ∩ RP2.invFun j₁ ⁻¹' (π '' (W₁ ∩ W₂))) :=
      (RP2.invFun_cont j₁).isOpen_inter_preimage (RP2.target_open j₁) hU_open
    have hev : (fun v => S2.toFun i (s₂ (RP2.invFun j₂ (RP2.trans j₁ j₂ v)))) =ᶠ[𝓝 v₁]
        (fun v => S2.toFun i (s₁ (RP2.invFun j₁ v))) := by
      filter_upwards [hopen_v1.mem_nhds hv1_U] with v hv
      rcases hv.2 with ⟨w, hw, hw_eq⟩
      have hπw2 : RP2.invFun j₁ v ∈ RP2.dom j₂ := by rw [← hw_eq]; exact hπW₂_sub ⟨w, hw.2, rfl⟩
      simp only [RealAnalyticManifold.trans]
      rw [RP2.left_inv j₂ hπw2, ← hw_eq, hs₂_i w hw.2, hs₁_i w hw.1]
    have hcomp : HasFDerivAt (fun v => S2.toFun i (s₂ (RP2.invFun j₂ (RP2.trans j₁ j₂ v))))
        ((fderiv ℝ (fun v => S2.toFun i (s₂ (RP2.invFun j₂ v))) v₂).comp
          (fderiv ℝ (RP2.trans j₁ j₂) v₁)) v₁ := by
      have hd1 := (RP2.trans_analytic j₁ j₂ v₁ hv1_dom).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun v => S2.toFun i (s₂ (RP2.invFun j₂ v))) (RP2.trans j₁ j₂ v₁) := by
        rw [← hv2_eq]; exact (hs₂_an v₂ hv2_in).differentiableAt
      have hc := hd2.hasFDerivAt.comp v₁ hd1.hasFDerivAt
      rwa [← hv2_eq] at hc
    have hfd : (fderiv ℝ (fun v => S2.toFun i (s₂ (RP2.invFun j₂ v))) v₂).comp
        (fderiv ℝ (RP2.trans j₁ j₂) v₁) =
        fderiv ℝ (fun v => S2.toFun i (s₁ (RP2.invFun j₁ v))) v₁ :=
      (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
    rw [hv2_eq, F.surface_compat α j₁ j₂ a v₁ ha hv1_dom, ← ContinuousLinearMap.comp_apply,
      ← hv2_eq, hfd]
  -- Now construct `F_up : AnalyticVectorFieldFamily P S2`:
  let evalUp (α : P.idx) (i : S2.idx) (au : (Fin m → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
    if hu : au.2 ∈ S2.target i then
      let h := hloc_any i au.2 hu
      let j := Classical.choose h
      let W := Classical.choose (Classical.choose_spec h)
      let s := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j v))) (RP2.toFun j (π (S2.invFun i au.2)))
        (F.localVec α j (au.1, RP2.toFun j (π (S2.invFun i au.2))))
    else 0
  have hevalUp_eq : ∀ (α : P.idx) (i : S2.idx) (a : Fin m → ℝ) (u : Fin 2 → ℝ)
      (ha : a ∈ P.target α) (hu : u ∈ S2.target i)
      (j : RP2.idx) (W : Set S2.carrier) (s : RP2.carrier → S2.carrier),
      IsOpen W → S2.invFun i u ∈ W → W ⊆ S2.dom i →
      IsOpen (π '' W) → π '' W ⊆ RP2.dom j →
      (∀ y ∈ π '' W, s y ∈ W ∧ π (s y) = y) → (∀ w ∈ W, s (π w) = w) →
      AnalyticOnNhd ℝ (fun v => S2.toFun i (s (RP2.invFun j v)))
        (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W)) →
      evalUp α i (a, u) =
        fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j v))) (RP2.toFun j (π (S2.invFun i u)))
          (F.localVec α j (a, RP2.toFun j (π (S2.invFun i u)))) := by
    intro α i a u ha hu j W s hW hxW hWsub hπW hπWsub hsp hsi hsan
    dsimp only [evalUp]
    simp only [hu, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_any i u hu)))
    exact hpull_indep α i a u ha hu _ j _ W _ s
      hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.2.2
      hW hxW hWsub hπW hπWsub hsp hsi hsan
  let F_up : AnalyticVectorFieldFamily P S2 :=
    { localVec := evalUp
      analytic := fun α i => by
        rintro ⟨a, u⟩ ⟨ha, hu⟩
        obtain ⟨j, W, s, hW, hxW, hWsub, _, hπW, hπWsub, _, hsp, hsi, hπan, hsan⟩ := hloc_any i u hu
        have hopen_u : IsOpen (S2.target i ∩ S2.invFun i ⁻¹' W) :=
          (S2.invFun_cont i).isOpen_inter_preimage (S2.target_open i) hW
        have hopen_au : IsOpen (P.target α ×ˢ (S2.target i ∩ S2.invFun i ⁻¹' W)) :=
          (P.target_open α).prod hopen_u
        have heq : evalUp α i =ᶠ[𝓝 (a, u)]
            fun q => fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j v)))
              (RP2.toFun j (π (S2.invFun i q.2)))
              (F.localVec α j (q.1, RP2.toFun j (π (S2.invFun i q.2)))) := by
          filter_upwards [hopen_au.mem_nhds ⟨ha, ⟨hu, hxW⟩⟩] with q hq
          exact hevalUp_eq α i q.1 q.2 hq.1 hq.2.1 j W s hW hq.2.2 hWsub hπW hπWsub hsp hsi hsan
        refine AnalyticAt.congr ?_ heq.symm
        set v := RP2.toFun j (π (S2.invFun i u))
        have hv_in : v ∈ RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W) := by
          refine ⟨RP2.mapsTo_toFun j (hπWsub ⟨S2.invFun i u, hxW, rfl⟩), ?_⟩
          change RP2.invFun j v ∈ π '' W
          rw [RP2.left_inv j (hπWsub ⟨S2.invFun i u, hxW, rfl⟩)]
          exact ⟨S2.invFun i u, hxW, rfl⟩
        have hπ_at : AnalyticAt ℝ (fun q : (Fin m → ℝ) × (Fin 2 → ℝ) => RP2.toFun j (π (S2.invFun i q.2))) (a, u) :=
          AnalyticAt.comp (f := fun q : (Fin m → ℝ) × (Fin 2 → ℝ) => q.2)
            (g := fun z => RP2.toFun j (π (S2.invFun i z))) (hπan u ⟨hu, hxW⟩) analyticAt_snd
        have hfd : AnalyticAt ℝ (fderiv ℝ (fun w => S2.toFun i (s (RP2.invFun j w)))) v :=
          (hsan v hv_in).fderiv
        have hF : AnalyticAt ℝ (F.localVec α j) (a, v) :=
          F.analytic α j (a, v) ⟨ha, hv_in.1⟩
        have hc1 : AnalyticAt ℝ
            (fun q : (Fin m → ℝ) × (Fin 2 → ℝ) =>
              fderiv ℝ (fun w => S2.toFun i (s (RP2.invFun j w))) (RP2.toFun j (π (S2.invFun i q.2)))) (a, u) :=
          AnalyticAt.comp (f := fun q : (Fin m → ℝ) × (Fin 2 → ℝ) => RP2.toFun j (π (S2.invFun i q.2)))
            (g := fderiv ℝ (fun w => S2.toFun i (s (RP2.invFun j w)))) hfd hπ_at
        have hc2 : AnalyticAt ℝ
            (fun q : (Fin m → ℝ) × (Fin 2 → ℝ) => F.localVec α j (q.1, RP2.toFun j (π (S2.invFun i q.2)))) (a, u) :=
          AnalyticAt.comp (f := fun q : (Fin m → ℝ) × (Fin 2 → ℝ) => (q.1, RP2.toFun j (π (S2.invFun i q.2))))
            (g := F.localVec α j) hF (analyticAt_fst.prod hπ_at)
        exact ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ)).analyticAt_bilinear _).comp (hc2.prod hc1)
      param_compat := fun α β i a u ha hu => by
        obtain ⟨j, W, s, hW, hxW, hWsub, _, hπW, hπWsub, _, hsp, hsi, _, hsan⟩ := hloc_any i u hu
        rw [hevalUp_eq β i (P.trans α β a) u (P.trans_mem_target ha) hu j W s hW hxW hWsub hπW hπWsub hsp hsi hsan,
          hevalUp_eq α i a u ha.1 hu j W s hW hxW hWsub hπW hπWsub hsp hsi hsan,
          F.param_compat α β j a _ ha (RP2.mapsTo_toFun j (hπWsub ⟨S2.invFun i u, hxW, rfl⟩))]
      surface_compat := fun α i₁ i₂ a u ha hu => by
        have hu1 : u ∈ S2.target i₁ := hu.1
        have hu2 : S2.trans i₁ i₂ u ∈ S2.target i₂ := S2.trans_mem_target hu
        have hpt : S2.invFun i₂ (S2.trans i₁ i₂ u) = S2.invFun i₁ u := by
          unfold RealAnalyticManifold.trans; exact S2.left_inv i₂ hu.2
        obtain ⟨j, W, s, hW, hxW, hWsub, _, hπW, hπWsub, hs_cont, hsp, hsi, _, hsan⟩ := hloc_any i₁ u hu1
        -- Shrink `W` to `W' = W ∩ S2.dom i₂` so `W' ⊆ S2.dom i₁ ∩ S2.dom i₂`:
        let W' := W ∩ S2.dom i₂
        have hW'_open : IsOpen W' := hW.inter (S2.dom_open i₂)
        have hxW' : S2.invFun i₁ u ∈ W' := ⟨hxW, hu.2⟩
        have hπW'_eq : π '' W' = (π '' W) ∩ s ⁻¹' W' := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨⟨w, hw.1, rfl⟩, by change s (π w) ∈ W'; rw [hsi w hw.1]; exact hw⟩
          · rintro ⟨hy0, hsy⟩; exact ⟨s y, hsy, (hsp y hy0).2⟩
        have hπW'_open : IsOpen (π '' W') := by
          rw [hπW'_eq]; exact hs_cont.isOpen_inter_preimage hπW hW'_open
        have hπW'_sub : π '' W' ⊆ RP2.dom j := (Set.image_mono Set.inter_subset_left).trans hπWsub
        have hsp' : ∀ y ∈ π '' W', s y ∈ W' ∧ π (s y) = y :=
          fun y hy => ⟨(hπW'_eq.subset hy).2, (hsp y (Set.image_mono Set.inter_subset_left hy)).2⟩
        have hsi' : ∀ w ∈ W', s (π w) = w := fun w hw => hsi w hw.1
        have hsan1 : AnalyticOnNhd ℝ (fun v => S2.toFun i₁ (s (RP2.invFun j v)))
            (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W')) :=
          hsan.mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.image_mono Set.inter_subset_left)))
        have hsan2 : AnalyticOnNhd ℝ (fun v => S2.toFun i₂ (s (RP2.invFun j v)))
            (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W')) := by
          intro v hv
          have hsv : s (RP2.invFun j v) ∈ W' := (hsp' _ hv.2).1
          have hdom : S2.toFun i₁ (s (RP2.invFun j v)) ∈ S2.transDom i₁ i₂ := by
            refine ⟨S2.mapsTo_toFun i₁ (hWsub hsv.1), ?_⟩
            change S2.invFun i₁ (S2.toFun i₁ (s (RP2.invFun j v))) ∈ S2.dom i₂
            rw [S2.left_inv i₁ (hWsub hsv.1)]; exact hsv.2
          have hcomp : AnalyticAt ℝ (fun w => S2.trans i₁ i₂ (S2.toFun i₁ (s (RP2.invFun j w)))) v :=
            AnalyticAt.comp (g := S2.trans i₁ i₂) (f := fun w => S2.toFun i₁ (s (RP2.invFun j w)))
              (S2.trans_analytic i₁ i₂ _ hdom) (hsan1 v hv)
          refine hcomp.congr ?_
          have hopen_v : IsOpen (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W')) :=
            (RP2.invFun_cont j).isOpen_inter_preimage (RP2.target_open j) hπW'_open
          filter_upwards [hopen_v.mem_nhds hv] with w hw
          simp only [RealAnalyticManifold.trans]
          rw [S2.left_inv i₁ (hWsub (hsp' _ hw.2).1.1)]
        rw [hevalUp_eq α i₁ a u ha hu1 j W' s hW'_open hxW' (Set.inter_subset_left.trans hWsub)
            hπW'_open hπW'_sub hsp' hsi' hsan1,
          hevalUp_eq α i₂ a (S2.trans i₁ i₂ u) ha hu2 j W' s hW'_open (by rwa [hpt])
            Set.inter_subset_right hπW'_open hπW'_sub hsp' hsi' hsan2, hpt]
        set v := RP2.toFun j (π (S2.invFun i₁ u))
        have hv_in : v ∈ RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W') := by
          refine ⟨RP2.mapsTo_toFun j (hπW'_sub ⟨S2.invFun i₁ u, hxW', rfl⟩), ?_⟩
          change RP2.invFun j v ∈ π '' W'
          rw [RP2.left_inv j (hπW'_sub ⟨S2.invFun i₁ u, hxW', rfl⟩)]
          exact ⟨S2.invFun i₁ u, hxW', rfl⟩
        have hs1_val : S2.toFun i₁ (s (RP2.invFun j v)) = u := by
          rw [RP2.left_inv j (hπW'_sub ⟨S2.invFun i₁ u, hxW', rfl⟩), hsi' _ hxW', S2.right_inv i₁ hu1]
        have hcomp : HasFDerivAt (fun w => S2.trans i₁ i₂ (S2.toFun i₁ (s (RP2.invFun j w))))
            ((fderiv ℝ (S2.trans i₁ i₂) u).comp
              (fderiv ℝ (fun w => S2.toFun i₁ (s (RP2.invFun j w))) v)) v := by
          have hd1 := (hsan1 v hv_in).differentiableAt
          have hd2 : DifferentiableAt ℝ (S2.trans i₁ i₂) (S2.toFun i₁ (s (RP2.invFun j v))) := by
            rw [hs1_val]; exact (S2.trans_analytic i₁ i₂ u hu).differentiableAt
          have hc := hd2.hasFDerivAt.comp v hd1.hasFDerivAt
          rwa [hs1_val] at hc
        have hev : (fun w => S2.trans i₁ i₂ (S2.toFun i₁ (s (RP2.invFun j w)))) =ᶠ[𝓝 v]
            (fun w => S2.toFun i₂ (s (RP2.invFun j w))) := by
          have hopen_v : IsOpen (RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W')) :=
            (RP2.invFun_cont j).isOpen_inter_preimage (RP2.target_open j) hπW'_open
          filter_upwards [hopen_v.mem_nhds hv_in] with w hw
          simp only [RealAnalyticManifold.trans]
          rw [S2.left_inv i₁ (hWsub (hsp' _ hw.2).1.1)]
        have hfd : (fderiv ℝ (S2.trans i₁ i₂) u).comp
            (fderiv ℝ (fun w => S2.toFun i₁ (s (RP2.invFun j w))) v) =
            fderiv ℝ (fun w => S2.toFun i₂ (s (RP2.invFun j w))) v :=
          (hcomp.congr_of_eventuallyEq hev.symm).fderiv.symm
        rw [← hfd, ContinuousLinearMap.comp_apply] }
  -- Apply `SphereGlobalFiniteness S2` to `F_up`:
  obtain ⟨N, hN⟩ := hS2_uf m P ‹_› F_up
  refine ⟨N, fun p => ?_⟩
  -- Auxiliary lemmas relating integral curves of `F_up.eval p` and `F.eval p`:
  have hproj_curve : ∀ γ : ℝ → S2.carrier, IsIntegralCurve (F_up.eval p) γ →
      IsIntegralCurve (F.eval p) (π ∘ γ) := by
    intro γ hγ
    refine ⟨hπ_cont.comp hγ.1, fun t j hj => ?_⟩
    obtain ⟨i, hi⟩ := S2.exists_chart (γ t)
    set u := S2.toFun i (γ t)
    have hu : u ∈ S2.target i := S2.mapsTo_toFun i hi
    obtain ⟨j₀, W, s, hW, hxW, hWsub, _, hπW, hπWsub, _, hsp, hsi, hπan, hsan⟩ := hloc_any i u hu
    have hγt_eq : S2.invFun i u = γ t := S2.left_inv i hi
    -- `π` sends `γ` to `F.eval p`: first compute in chart `j₀`, then transition to `j`:
    have hγ_deriv : HasDerivAt (fun r => S2.toFun i (γ r)) ((F_up.eval p).localVec i u) t :=
      hγ.2 t i hi
    have hπ_deriv : HasFDerivAt (fun z => RP2.toFun j₀ (π (S2.invFun i z)))
        (fderiv ℝ (fun z => RP2.toFun j₀ (π (S2.invFun i z))) u) u :=
      (hπan u ⟨hu, hxW⟩).differentiableAt.hasFDerivAt
    -- Local inverse identity: `fderiv (RP2.toFun j₀ ∘ π ∘ S2.invFun i) u ∘ fderiv (S2.toFun i ∘ s ∘ RP2.invFun j₀) v = id`!
    set v₀ := RP2.toFun j₀ (π (γ t))
    have hv₀_in : v₀ ∈ RP2.target j₀ ∩ RP2.invFun j₀ ⁻¹' (π '' W) := by
      refine ⟨RP2.mapsTo_toFun j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩), ?_⟩
      change RP2.invFun j₀ v₀ ∈ π '' W
      rw [RP2.left_inv j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩)]
      exact ⟨γ t, by rwa [← hγt_eq], rfl⟩
    have hcomp_id : (fderiv ℝ (fun z => RP2.toFun j₀ (π (S2.invFun i z))) u).comp
        (fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j₀ v))) v₀) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      have hs_val : S2.toFun i (s (RP2.invFun j₀ v₀)) = u := by
        rw [RP2.left_inv j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩),
          hsi (γ t) (by rwa [← hγt_eq])]
      have h1 : HasFDerivAt (fun v => S2.toFun i (s (RP2.invFun j₀ v)))
          (fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j₀ v))) v₀) v₀ :=
        (hsan v₀ hv₀_in).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun z => RP2.toFun j₀ (π (S2.invFun i z)))
          (fderiv ℝ (fun z => RP2.toFun j₀ (π (S2.invFun i z))) u)
          (S2.toFun i (s (RP2.invFun j₀ v₀))) := by
        rwa [hs_val]
      have hcc := h2.comp v₀ h1
      have hev : (fun v => RP2.toFun j₀ (π (S2.invFun i (S2.toFun i (s (RP2.invFun j₀ v)))))) =ᶠ[𝓝 v₀] id := by
        have hopen_v : IsOpen (RP2.target j₀ ∩ RP2.invFun j₀ ⁻¹' (π '' W)) :=
          (RP2.invFun_cont j₀).isOpen_inter_preimage (RP2.target_open j₀) hπW
        filter_upwards [hopen_v.mem_nhds hv₀_in] with v hv
        simp only [id_eq]
        rw [S2.left_inv i (hWsub (hsp _ hv.2).1), (hsp _ hv.2).2, RP2.right_inv j₀ hv.1]
      exact (hcc.congr_of_eventuallyEq hev.symm).fderiv.symm.trans (hasFDerivAt_id v₀).fderiv
    -- Evaluate `(F_up.eval p).localVec i u`:
    have hα_spec := Classical.choose_spec (P.exists_chart p)
    set α := Classical.choose (P.exists_chart p)
    have hFup_val : (F_up.eval p).localVec i u =
        fderiv ℝ (fun v => S2.toFun i (s (RP2.invFun j₀ v))) v₀ ((F.eval p).localVec j₀ v₀) := by
      change evalUp α i (P.toFun α p, u) = _
      rw [hevalUp_eq α i (P.toFun α p) u (P.mapsTo_toFun α hα_spec) hu j₀ W s hW hxW hWsub
        hπW hπWsub hsp hsi hsan, hγt_eq]
      rfl
    have hderiv_j0 : HasDerivAt (fun r => RP2.toFun j₀ (π (γ r))) ((F.eval p).localVec j₀ v₀) t := by
      have hc := hπ_deriv.comp_hasDerivAt t hγ_deriv
      have hev : ((fun z => RP2.toFun j₀ (π (S2.invFun i z))) ∘ fun r => S2.toFun i (γ r)) =ᶠ[𝓝 t]
          fun r => RP2.toFun j₀ (π (γ r)) := by
        filter_upwards [((S2.dom_open i).preimage hγ.1).mem_nhds hi] with r hr
        simp only [Function.comp_apply]; rw [S2.left_inv i hr]
      have hc' := hc.congr_of_eventuallyEq hev.symm
      rw [hFup_val, ← ContinuousLinearMap.comp_apply, hcomp_id, ContinuousLinearMap.id_apply] at hc'
      exact hc'
    -- Transition from `j₀` to `j`:
    have hv₀_trans : v₀ ∈ RP2.transDom j₀ j := by
      refine ⟨RP2.mapsTo_toFun j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩), ?_⟩
      change RP2.invFun j₀ v₀ ∈ RP2.dom j
      rw [RP2.left_inv j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩)]; exact hj
    have htr := (RP2.trans_analytic j₀ j v₀ hv₀_trans).differentiableAt.hasFDerivAt.comp_hasDerivAt t hderiv_j0
    have hev2 : (RP2.trans j₀ j ∘ fun r => RP2.toFun j₀ (π (γ r))) =ᶠ[𝓝 t]
        fun r => RP2.toFun j ((π ∘ γ) r) := by
      filter_upwards [((RP2.dom_open j₀).preimage (hπ_cont.comp hγ.1)).mem_nhds
        (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩)] with r hr
      have hr' : π (γ r) ∈ RP2.dom j₀ := hr
      simp only [Function.comp_apply, RealAnalyticManifold.trans]
      rw [RP2.left_inv j₀ hr']
    have htr' : HasDerivAt (fun r => RP2.toFun j ((π ∘ γ) r))
        ((fderiv ℝ (RP2.trans j₀ j) v₀) ((F.eval p).localVec j₀ v₀)) t :=
      htr.congr_of_eventuallyEq hev2.symm
    rw [← (F.eval p).compat j₀ j v₀ hv₀_trans] at htr'
    have hval_j : RP2.trans j₀ j v₀ = RP2.toFun j ((π ∘ γ) t) := by
      simp only [RealAnalyticManifold.trans, Function.comp_apply, v₀]
      rw [RP2.left_inv j₀ (hπWsub ⟨γ t, by rwa [← hγt_eq], rfl⟩)]
    rwa [hval_j] at htr'
  have hlift_curve : ∀ γ : ℝ → RP2.carrier, IsIntegralCurve (F.eval p) γ →
      ∀ γ_up : ℝ → S2.carrier, Continuous γ_up → (∀ t, π (γ_up t) = γ t) →
      IsIntegralCurve (F_up.eval p) γ_up := by
    intro γ hγ γ_up hγup_cont hπeq
    refine ⟨hγup_cont, fun t i hi => ?_⟩
    set u := S2.toFun i (γ_up t)
    have hu : u ∈ S2.target i := S2.mapsTo_toFun i hi
    obtain ⟨j, W, s, hW, hxW, hWsub, _, hπW, hπWsub, _, hsp, hsi, _, hsan⟩ := hloc_any i u hu
    have hγt_eq : S2.invFun i u = γ_up t := S2.left_inv i hi
    have hγt_W : γ_up t ∈ W := by rwa [← hγt_eq]
    have hπγ_dom : γ t ∈ RP2.dom j := by
      rw [← hπeq t]; exact hπWsub ⟨γ_up t, hγt_W, rfl⟩
    have hγ_deriv : HasDerivAt (fun r => RP2.toFun j (γ r)) ((F.eval p).localVec j (RP2.toFun j (γ t))) t :=
      hγ.2 t j hπγ_dom
    set v := RP2.toFun j (γ t)
    have hv_in : v ∈ RP2.target j ∩ RP2.invFun j ⁻¹' (π '' W) := by
      refine ⟨RP2.mapsTo_toFun j hπγ_dom, ?_⟩
      change RP2.invFun j v ∈ π '' W
      rw [RP2.left_inv j hπγ_dom, ← hπeq t]; exact ⟨γ_up t, hγt_W, rfl⟩
    have hcomp := (hsan v hv_in).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    have hev : ((fun w => S2.toFun i (s (RP2.invFun j w))) ∘ fun r => RP2.toFun j (γ r)) =ᶠ[𝓝 t]
        fun r => S2.toFun i (γ_up r) := by
      filter_upwards [(hW.preimage hγup_cont).mem_nhds hγt_W] with r hr
      simp only [Function.comp_apply]
      have hdom_r : γ r ∈ RP2.dom j := by rw [← hπeq r]; exact hπWsub ⟨γ_up r, hr, rfl⟩
      rw [RP2.left_inv j hdom_r, ← hπeq r, hsi (γ_up r) hr]
    have hcomp' := hcomp.congr_of_eventuallyEq hev.symm
    have hα_spec := Classical.choose_spec (P.exists_chart p)
    set α := Classical.choose (P.exists_chart p)
    have hFup_val : (F_up.eval p).localVec i u =
        fderiv ℝ (fun w => S2.toFun i (s (RP2.invFun j w))) v ((F.eval p).localVec j v) := by
      change evalUp α i (P.toFun α p, u) = _
      rw [hevalUp_eq α i (P.toFun α p) u (P.mapsTo_toFun α hα_spec) hu j W s hW hxW hWsub
        hπW hπWsub hsp hsi hsan, hγt_eq, hπeq t]
      rfl
    rwa [← hFup_val] at hcomp'
  -- Every isolated periodic orbit `O` downstairs lifts to an isolated periodic orbit `O_up` upstairs
  -- with `π '' O_up = O`:
  have hlift_iso : ∀ O : Set RP2.carrier, IsIsolatedPeriodicOrbit (F.eval p) O →
      ∃ O_up : Set S2.carrier, IsIsolatedPeriodicOrbit (F_up.eval p) O_up ∧ π '' O_up = O := by
    rintro O ⟨⟨γ, T, hT, hper, ⟨t₁, t₂, hne⟩, hcurve, hrange⟩, W, hWopen, hOW, hiso⟩
    obtain ⟨x₀, hx₀⟩ := hπ_surj (γ 0)
    have hlocal_cov : ∀ x : S2.carrier, ∃ (W₀ : Set S2.carrier) (s : RP2.carrier → S2.carrier),
        IsOpen W₀ ∧ x ∈ W₀ ∧ Disjoint W₀ (ι '' W₀) ∧ IsOpen (π '' W₀) ∧
        ContinuousOn s (π '' W₀) ∧ (∀ y ∈ π '' W₀, s y ∈ W₀ ∧ π (s y) = y) ∧
        (∀ w ∈ W₀, s (π w) = w) := by
      intro x
      obtain ⟨_, _, _, _, _, W₀, s, h1, h2, _, h3, h4, _, h5, h6, h7, _⟩ := hloc x
      exact ⟨W₀, s, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨γ_up, hγup_cont, hγup0, hπeq⟩ :=
      doubleCover_path_lift hπ_cont hι_cont hπ_surj hι_inv hι_free hfib hlocal_cov hcurve.1 hx₀
    have hγup_curve : IsIntegralCurve (F_up.eval p) γ_up :=
      hlift_curve γ hcurve γ_up hγup_cont hπeq
    -- Periodicity of `γ_up` (either `T` or `2 * T`):
    have hshift : (∀ t, γ_up (t + T) = γ_up t) ∨ (∀ t, γ_up (t + T) = ι (γ_up t)) := by
      let A := {t : ℝ | γ_up (t + T) = γ_up t}
      let B := {t : ℝ | γ_up (t + T) = ι (γ_up t)}
      have hA_cl : IsClosed A := isClosed_eq (hγup_cont.comp (continuous_id.add continuous_const)) hγup_cont
      have hB_cl : IsClosed B := isClosed_eq (hγup_cont.comp (continuous_id.add continuous_const)) (hι_cont.comp hγup_cont)
      have hcov : A ∪ B = Set.univ := by
        ext t; simp only [mem_union, mem_univ, iff_true]
        exact (hfib _ _).mp ((hπeq (t + T)).trans ((hper t).trans (hπeq t).symm))
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro t htA htB
        exact hι_free (γ_up t) (htB.symm.trans htA)
      have hA_open : IsOpen A := by
        have hcomp : Aᶜ = B := by
          ext t; simp only [mem_compl_iff]
          constructor
          · intro h; rcases (Set.ext_iff.mp hcov t).mpr trivial with hA | hB
            · exact absurd hA h
            · exact hB
          · intro hB hA; exact Set.disjoint_left.mp hdisj hA hB
        rw [← isClosed_compl_iff, hcomp]; exact hB_cl
      rcases (Set.ext_iff.mp hcov 0).mpr trivial with h0A | h0B
      · left
        have hAu := IsClopen.eq_univ ⟨hA_cl, hA_open⟩ ⟨0, h0A⟩
        intro t; exact (Set.ext_iff.mp hAu t).mpr trivial
      · right
        have hB_open : IsOpen B := by
          have hcomp : Bᶜ = A := by
            ext t; simp only [mem_compl_iff]
            constructor
            · intro h; rcases (Set.ext_iff.mp hcov t).mpr trivial with hA | hB
              · exact hA
              · exact absurd hB h
            · intro hA hB; exact Set.disjoint_left.mp hdisj hA hB
          rw [← isClosed_compl_iff, hcomp]; exact hA_cl
        have hBu := IsClopen.eq_univ ⟨hB_cl, hB_open⟩ ⟨0, h0B⟩
        intro t; exact (Set.ext_iff.mp hBu t).mpr trivial
    have hper_up : Function.Periodic γ_up (2 * T) := by
      intro t
      rcases hshift with hT1 | hT2
      · calc γ_up (t + 2 * T) = γ_up ((t + T) + T) := by ring_nf
          _ = γ_up (t + T) := hT1 (t + T)
          _ = γ_up t := hT1 t
      · calc γ_up (t + 2 * T) = γ_up ((t + T) + T) := by ring_nf
          _ = ι (γ_up (t + T)) := hT2 (t + T)
          _ = ι (ι (γ_up t)) := congrArg ι (hT2 t)
          _ = γ_up t := hι_inv (γ_up t)
    set O_up := Set.range γ_up
    have hπO : π '' O_up = O := by
      rw [← hrange, ← Set.range_comp]
      congr 1; funext t; exact hπeq t
    have hper_Oup : IsPeriodicOrbit (F_up.eval p) O_up :=
      ⟨γ_up, 2 * T, by linarith, hper_up,
        ⟨t₁, t₂, fun h => hne (by rw [← hπeq t₁, ← hπeq t₂, h])⟩, hγup_curve, rfl⟩
    -- Compactness of `O_up` (image of `[0, 2*T]`):
    have hOup_compact : IsCompact O_up := by
      have hsub : O_up = γ_up '' Icc 0 (2 * T) := by
        ext x; constructor
        · rintro ⟨t, rfl⟩
          have h2T : 0 < 2 * T := by linarith
          set k := ⌊t / (2 * T)⌋
          have hmem : t - k * (2 * T) ∈ Icc 0 (2 * T) := by
            have h1 := Int.floor_le (t / (2 * T))
            have h2 := Int.lt_floor_add_one (t / (2 * T))
            constructor
            · have := (le_div_iff₀ h2T).mp h1; linarith
            · have := (div_lt_iff₀ h2T).mp h2; linarith
          refine ⟨t - k * (2 * T), hmem, ?_⟩
          have hper_z : ∀ (m : ℤ) (s : ℝ), γ_up (s + m * (2 * T)) = γ_up s := by
            intro m
            induction m using Int.induction_on with
            | zero => intro s; simp
            | succ n ih =>
              intro s
              have hstep : s + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * T) = (s + (n : ℝ) * (2 * T)) + 2 * T := by
                push_cast; ring
              rw [hstep, hper_up]
              simpa using ih s
            | pred n ih =>
              intro s
              have h1 := hper_up (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * T))
              have h2 : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * T) + 2 * T = s + ((-(n : ℤ) : ℤ) : ℝ) * (2 * T) := by
                push_cast; ring
              rw [h2] at h1
              exact h1.symm.trans (ih s)
          have hadd : t = (t - k * (2 * T)) + k * (2 * T) := by ring
          conv_rhs => rw [hadd]
          exact (hper_z k _).symm
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      rw [hsub]
      exact isCompact_Icc.image hγup_cont
    -- Helper: any periodic orbit `O'` of `F_up.eval p` projects to a periodic orbit `π '' O'` of `F.eval p`:
    have hproj_per : ∀ O' : Set S2.carrier, IsPeriodicOrbit (F_up.eval p) O' →
        IsPeriodicOrbit (F.eval p) (π '' O') := by
      rintro O' ⟨γ', T', hT', hper', ⟨a₁, a₂, hne'⟩, hc', hr'⟩
      refine ⟨π ∘ γ', T', hT', fun t => by simp [hper' t], ?_, hproj_curve γ' hc', by rw [← hr', Set.range_comp]⟩
      by_contra hconst
      push Not at hconst
      have hall : ∀ t, γ' t = γ' a₁ ∨ γ' t = ι (γ' a₁) :=
        fun t => (hfib _ _).mp (hconst t a₁)
      -- Connectedness of `ℝ` forces `γ'` constant since `{γ' a₁}` and `{ι (γ' a₁)}` are disjoint closed sets:
      let A := {t : ℝ | γ' t = γ' a₁}
      let B := {t : ℝ | γ' t = ι (γ' a₁)}
      have hAcl : IsClosed A := isClosed_eq hc'.1 continuous_const
      have hBcl : IsClosed B := isClosed_eq hc'.1 continuous_const
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t hA hB => hι_free (γ' a₁) (hB.symm.trans hA)
      have hcov : A ∪ B = Set.univ := Set.ext fun t => ⟨fun _ => trivial, fun _ => hall t⟩
      have hAopen : IsOpen A := by
        rw [← isClosed_compl_iff]
        have : Aᶜ = B := Set.ext fun t => ⟨fun h => (hall t).resolve_left h, fun hB hA => Set.disjoint_left.mp hdisj hA hB⟩
        rw [this]; exact hBcl
      have hAu := IsClopen.eq_univ ⟨hAcl, hAopen⟩ ⟨a₁, rfl⟩
      exact hne' (((Set.ext_iff.mp hAu a₂).mpr trivial).symm)
    -- Now separate `O_up` from `ι '' O_up` if they are disjoint; in either case prove `O_up` is isolated!
    refine ⟨O_up, ⟨hper_Oup, ?_⟩, hπO⟩
    by_cases hdisj : Disjoint O_up (ι '' O_up)
    · -- Case 1: two disjoint compact lifts in `T2Space S2.carrier`!
      have hι_compact : IsCompact (ι '' O_up) := hOup_compact.image hι_cont
      obtain ⟨U₁, U₂, hU₁_open, _, hO_U₁, hι_U₂, hU_disj⟩ :=
        normal_separation hOup_compact.isClosed hι_compact.isClosed hdisj
      refine ⟨π ⁻¹' W ∩ U₁, (hWopen.preimage hπ_cont).inter hU₁_open,
        fun x hx => ⟨hOW (by rw [← hπO]; exact ⟨x, hx, rfl⟩), hO_U₁ hx⟩, ?_⟩
      intro O' hO' hO'_sub
      have hπO'_eq : π '' O' = O :=
        hiso (π '' O') (hproj_per O' hO') (Set.image_subset_iff.mpr (hO'_sub.trans Set.inter_subset_left))
      -- Every `x ∈ O'` has `π x ∈ O = π '' O_up`, so `x ∈ O_up` or `x ∈ ι '' O_up`;
      -- since `O' ⊆ U₁` is disjoint from `ι '' O_up`, `O' ⊆ O_up`!
      have hO'_in : O' ⊆ O_up := by
        intro x hx
        have hπx : π x ∈ π '' O_up := by rw [hπO, ← hπO'_eq]; exact ⟨x, hx, rfl⟩
        rcases hπx with ⟨y, hy, hyEq⟩
        rcases (hfib x y).mp hyEq.symm with rfl | hιy
        · exact hy
        · exfalso
          exact Set.disjoint_left.mp hU_disj (hO'_sub hx).2 (hι_U₂ ⟨y, hy, hιy.symm⟩)
      -- Since `O'` and `O_up` are integral curves sharing a point, `integralCurve_unique` gives `O' = O_up`!
      rcases hO' with ⟨γ', T', _, _, _, hc', hr'⟩
      have h0_mem : γ' 0 ∈ O_up := hO'_in (by rw [← hr']; exact ⟨0, rfl⟩)
      rcases h0_mem with ⟨t₀, ht₀⟩
      have hshift_curve : IsIntegralCurve (F_up.eval p) (fun t => γ_up (t + t₀)) := by
        refine ⟨hγup_cont.comp (continuous_id.add continuous_const), fun t i hi => ?_⟩
        have hd := (hγup_curve.2 (t + t₀) i hi).scomp t ((hasDerivAt_id t).add_const t₀)
        rw [one_smul] at hd
        exact hd
      have heq_γ : γ' = fun t => γ_up (t + t₀) :=
        integralCurve_unique hc' hshift_curve (by rw [zero_add, ht₀])
      rw [← hr', heq_γ]
      ext x; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t + t₀, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨t - t₀, by ring_nf⟩
    · -- Case 2: `O_up` meets `ι '' O_up`; then `π ⁻¹' W` itself isolates `O_up`!
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨x_hit, hx_in, ⟨y_hit, hy_in, hι_hit⟩⟩ := hdisj
      -- Since `x_hit ∈ O_up` and `ι y_hit = x_hit`, `π ⁻¹' O = O_up` (Wait: `O'` contains a point of `O_up` or `ι '' O_up`!)
      -- Actually, `ι` preserves `F_up.eval p`? Wait: `π ∘ ι = π`, so `ι ∘ γ_up` is ALSO a lift of `γ`,
      -- hence an integral curve of `F_up.eval p`! Since `(ι ∘ γ_up)(t_y) = x_hit = γ_up(t_x)`,
      -- `integralCurve_unique` gives `ι '' O_up = O_up`!!
      have hι_Oup : ι '' O_up = O_up := by
        rcases hx_in with ⟨tx, htx⟩
        rcases hy_in with ⟨ty, hty⟩
        have hι_curve : IsIntegralCurve (F_up.eval p) (fun t => ι (γ_up (t + ty))) := by
          refine hlift_curve (fun t => γ (t + ty)) ?_ (fun t => ι (γ_up (t + ty)))
            (hι_cont.comp (hγup_cont.comp (continuous_id.add continuous_const))) ?_
          · refine ⟨hcurve.1.comp (continuous_id.add continuous_const), fun t j hj => ?_⟩
            have hd := (hcurve.2 (t + ty) j hj).scomp t ((hasDerivAt_id t).add_const ty)
            rw [one_smul] at hd; exact hd
          · intro t; exact ((hfib _ _).mpr (Or.inr rfl)).trans (hπeq (t + ty))
        have hshift_curve : IsIntegralCurve (F_up.eval p) (fun t => γ_up (t + tx)) := by
          refine ⟨hγup_cont.comp (continuous_id.add continuous_const), fun t i hi => ?_⟩
          have hd := (hγup_curve.2 (t + tx) i hi).scomp t ((hasDerivAt_id t).add_const tx)
          rw [one_smul] at hd; exact hd
        have heq_γ : (fun t => ι (γ_up (t + ty))) = fun t => γ_up (t + tx) :=
          integralCurve_unique hι_curve hshift_curve
            (by rw [zero_add, zero_add, hty, htx, hι_hit])
        ext z; constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
          have h := congrFun heq_γ (t - ty)
          change ι (γ_up (t - ty + ty)) = γ_up (t - ty + tx) at h
          rw [sub_add_cancel] at h
          exact ⟨t - ty + tx, h.symm⟩
        · rintro ⟨t, rfl⟩
          have h := congrFun heq_γ (t - tx)
          change ι (γ_up (t - tx + ty)) = γ_up (t - tx + tx) at h
          rw [sub_add_cancel] at h
          exact ⟨γ_up (t - tx + ty), ⟨t - tx + ty, rfl⟩, h⟩
      refine ⟨π ⁻¹' W, hWopen.preimage hπ_cont,
        fun x hx => hOW (by rw [← hπO]; exact ⟨x, hx, rfl⟩), ?_⟩
      intro O' hO' hO'_sub
      have hπO'_eq : π '' O' = O :=
        hiso (π '' O') (hproj_per O' hO') (Set.image_subset_iff.mpr hO'_sub)
      have hO'_in : O' ⊆ O_up := by
        intro x hx
        have hπx : π x ∈ π '' O_up := by rw [hπO, ← hπO'_eq]; exact ⟨x, hx, rfl⟩
        rcases hπx with ⟨y, hy, hyEq⟩
        rcases (hfib x y).mp hyEq.symm with rfl | hιy
        · exact hy
        · rw [← hι_Oup]; exact ⟨y, hy, hιy.symm⟩
      rcases hO' with ⟨γ', T', _, _, _, hc', hr'⟩
      have h0_mem : γ' 0 ∈ O_up := hO'_in (by rw [← hr']; exact ⟨0, rfl⟩)
      rcases h0_mem with ⟨t₀, ht₀⟩
      have hshift_curve : IsIntegralCurve (F_up.eval p) (fun t => γ_up (t + t₀)) := by
        refine ⟨hγup_cont.comp (continuous_id.add continuous_const), fun t i hi => ?_⟩
        have hd := (hγup_curve.2 (t + t₀) i hi).scomp t ((hasDerivAt_id t).add_const t₀)
        rw [one_smul] at hd; exact hd
      have heq_γ : γ' = fun t => γ_up (t + t₀) :=
        integralCurve_unique hc' hshift_curve
          (by rw [zero_add, ht₀])
      rw [← hr', heq_γ]
      ext x; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t + t₀, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨t - t₀, by ring_nf⟩
  -- Inject `Isolated(F.eval p)` into `Isolated(F_up.eval p)` via `hlift_iso`:
  let S_down := {O : Set RP2.carrier | IsIsolatedPeriodicOrbit (F.eval p) O}
  let S_up := {O : Set S2.carrier | IsIsolatedPeriodicOrbit (F_up.eval p) O}
  have hle : S_down.encard ≤ S_up.encard := by
    let g : Set RP2.carrier → Set S2.carrier := fun O =>
      if h : O ∈ S_down then Classical.choose (hlift_iso O h) else ∅
    have hg_maps : MapsTo g S_down S_up := by
      intro O hO
      simp only [g, hO, ↓reduceDIte]
      exact (Classical.choose_spec (hlift_iso O hO)).1
    have hg_inj : Set.InjOn g S_down := by
      intro O₁ hO₁ O₂ hO₂ hEq
      simp only [g, hO₁, hO₂, ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hlift_iso O₁ hO₁)).2
      have h2 := (Classical.choose_spec (hlift_iso O₂ hO₂)).2
      rw [← h1, ← h2, hEq]
    calc S_down.encard = (g '' S_down).encard := (hg_inj.encard_image).symm
      _ ≤ S_up.encard := Set.encard_le_encard hg_maps.image_subset
  exact le_trans hle (hN p)

end SurfaceCycles

