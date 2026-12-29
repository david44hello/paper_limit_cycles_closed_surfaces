-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Leg
@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Periodic.PolygonFlow
open Stability

variable {k : ℕ}

/-- The endpoint after the first `j` legs, with the initial value at the empty prefix. -/
private def endpoint (f : System k) : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => if hj : j < k then terminalMap (f ⟨j, hj⟩) 0 1 ∘ endpoint f j else endpoint f j

private theorem endpoint_succ (f : System k) {j : ℕ} (hj : j < k) :
    endpoint f (j + 1) = terminalMap (f ⟨j, hj⟩) 0 1 ∘ endpoint f j := by
  rw [endpoint, dite_eq_left hj]

/-- Joint convergence at the initial value, retaining solutions between successive
endpoints so that the perturbed composition is realized by an admissible path. -/
private structure PrefixDependence (f : System k) (g : ℝ → System k) (V : ℝ → Region k)
    (x y : ℝ) (j : ℕ) : Prop where
  value : endpoint f j x = y
  diff : DifferentiableAt ℝ (endpoint f j) x
  nearby : ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝 x, DifferentiableAt ℝ (endpoint (g p.1) j) p.2 ∧
    ∀ i : Fin k, i.val < j → ∃ u : ℝ → ℝ,
      u 0 = endpoint (g p.1) i.val p.2 ∧ u 1 = endpoint (g p.1) (i.val + 1) p.2 ∧
      (∀ t ∈ Icc (0:ℝ) 1, V p.1 i t (u t)) ∧ Solves (g p.1 i) 0 1 u
  tendsto_value : Tendsto (fun p : Plane => endpoint (g p.1) j p.2)
    (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 y)
  tendsto_deriv : Tendsto (fun p : Plane => deriv (endpoint (g p.1) j) p.2)
    (𝓝[>] (0:ℝ) ×ˢ 𝓝 x) (𝓝 (deriv (endpoint f j) x))

private theorem dependence_of_connects (h : LegDependence)
    {f : System k} {U : Region k} {g : ℝ → System k} {V : ℝ → Region k}
    (ha : Approaches f U g V) {x y : ℝ} (hc : Connects f U x y) :
    PrefixDependence f g V x y k := by
  obtain ⟨v, u, rfl, rfl, hu⟩ := hc
  suffices ∀ j : ℕ, j ≤ k → PrefixDependence f g V (v 0) (v j) j from this k le_rfl
  intro j hj
  induction j with
  | zero =>
    refine ⟨rfl, differentiableAt_id, ?_, tendsto_snd, ?_⟩
    · exact Eventually.of_forall fun _ =>
        ⟨differentiableAt_id, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · simp only [endpoint, deriv_id]
      exact tendsto_const_nhds
  | succ j ih =>
    have hjk : j < k := hj
    specialize ih (Nat.le_of_lt hjk)
    let i : Fin k := ⟨j, hjk⟩
    obtain ⟨h₀, h₁, hU, hs⟩ := hu i
    have hstart : u i 0 = endpoint f j (v 0) := h₀.trans ih.value.symm
    have hend : u i 1 = v (j + 1) := h₁
    have hleg := h f U g V ha i (u i) hs hU
    dsimp only at hleg
    rw [hstart, hend] at hleg
    obtain ⟨hval, hdiff, hnear, hlim, hderiv⟩ := hleg
    -- The next leg starts at the moving endpoint of the preceding legs.
    have hinput : Tendsto (fun p : Plane => (p.1, endpoint (g p.1) j p.2))
        (𝓝[>] (0:ℝ) ×ˢ 𝓝 (v 0)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 (endpoint f j (v 0))) := by
      rw [ih.value]
      exact tendsto_fst.prodMk ih.tendsto_value
    have hnext := hinput.eventually hnear
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [endpoint_succ f hjk]
      exact hval
    · rw [endpoint_succ f hjk]
      exact hdiff.comp _ ih.diff
    · filter_upwards [ih.nearby, hnext] with p hprev hlast
      rw [endpoint_succ _ hjk]
      refine ⟨hlast.1.comp _ hprev.1, ?_⟩
      intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | heq
      · exact hprev.2 l hlt
      · have hli : l = i := Fin.ext heq
        subst l
        simpa only [i, endpoint_succ _ hjk, Function.comp_apply] using hlast.2
    · simp only [endpoint_succ _ hjk]
      exact hlim.comp hinput
    · simp only [endpoint_succ _ hjk]
      rw [deriv_comp _ hdiff ih.diff]
      refine ((hderiv.comp hinput).mul ih.tendsto_deriv).congr' ?_
      filter_upwards [ih.nearby, hnext] with p hprev hlast
      exact (deriv_comp _ hlast.1 hprev.1).symm

/-- Finite ordered compositions inherit the convergence of the individual legs. -/
theorem concatenate (h : LegDependence) : ReturnDependence := by
  intro k f U g V ha x R hR
  have hpaths : ∀ᶠ z in 𝓝 x, PrefixDependence f g V z (R z) k :=
    hR.mono fun _ hz => dependence_of_connects h ha hz
  have hx := hpaths.self_of_nhds
  refine ⟨fun r => endpoint (g r) k, ?_, ?_, ?_⟩
  · filter_upwards [hx.nearby] with p hp
    choose u hu using fun i : Fin k => hp.2 i i.isLt
    exact ⟨⟨fun j => endpoint (g p.1) j p.2, u, rfl, rfl, hu⟩, hp.1⟩
  · filter_upwards [hpaths] with z hz
    have hfixed : Tendsto (fun r : ℝ => (r, z)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 z) :=
      tendsto_id.prodMk tendsto_const_nhds
    exact hz.tendsto_value.comp hfixed
  · -- Every nearby admissible path has the prescribed endpoint, so the germs agree.
    have heq : endpoint f k =ᶠ[𝓝 x] R := hpaths.mono fun _ hz => hz.value
    rw [← heq.deriv_eq]
    exact hx.tendsto_deriv

end Periodic.PolygonFlow
