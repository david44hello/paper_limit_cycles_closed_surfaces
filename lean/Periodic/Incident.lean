-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.PolygonFlow
public import Periodic.Flow
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Periodic.PolygonFlow

open PolygonData

/-- At the cut in the polygon, a nearby trajectory can have different initial and
terminal values. Test the last denominator at the initial value and the first
denominator at the terminal value, using the closed trajectory for both tests. -/
private theorem opposite_endpoint_tests {k b : ℕ} (hk : 3 ≤ k) {P B : System k}
    (hb : ∀ i, Deg k b (B i)) {x : ℝ} (h : PiecewiseShift.Relation P B x x)
    {R : ℝ → ℝ} (hfix : R x = x) (hR : ContinuousAt R x) :
    ∀ᶠ z in 𝓝 x, (∀ j : Fin k, j.val + 1 = k → B j 1 z ≠ 0) ∧
      (∀ i : Fin k, i.val = 0 → B i 0 (R z) ≠ 0) := by
  obtain ⟨v, u, hv₀, hvk, legs⟩ := h
  let first : Fin k := ⟨0, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  have hfirst : first.val = 0 := rfl
  have hlast : last.val + 1 = k := Nat.sub_add_cancel (show 1 ≤ k by omega)
  have h₀ := (legs first).2.2.1 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := (legs last).2.2.1 1 (right_mem_Icc.mpr zero_le_one)
  rw [(legs first).1, hfirst, hv₀] at h₀
  rw [(legs last).2.1, hlast, hvk] at h₁
  have cont (i : Fin k) (t : ℝ) : Continuous (B i t) := by
    have hB : Continuous (Function.uncurry (B i)) :=
      continuous_iff_continuousAt.mpr fun p => ((hb i).analytic p).continuousAt
    exact hB.comp (show Continuous (fun y : ℝ => (t, y)) from
      continuous_const.prodMk continuous_id)
  have hend : Tendsto R (𝓝 x) (𝓝 x) := by simpa only [hfix] using hR.tendsto
  filter_upwards [(cont last 1).continuousAt.eventually_ne h₁,
    hend.eventually ((cont first 0).continuousAt.eventually_ne h₀)] with z hz hw
  constructor
  · intro j hj
    have he : j = last := Fin.ext (Nat.add_right_cancel (hj.trans hlast.symm))
    exact he.symm ▸ hz
  · intro i hi
    have he : i = first := Fin.ext (hi.trans hfirst.symm)
    exact he.symm ▸ hw

/-- A simple scalar return persists on the region where every incident side
has positive denominator product, including both sides at every vertex. -/
theorem simple_incident {k : ℕ} (hk : 3 ≤ k) (F : PolygonData.Frame k)
    {P B C : System k} {b : ℕ} (hb : ∀ i, Deg k b (B i))
    (hc : C = B ∨ (C = 1 ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < B i t x))
    {x : ℝ} (h : PiecewiseShift.SimpleClosed P B x) :
    SimpleReturn (plain P B) (incident F B C) x := by
  obtain ⟨R, hfix, hrel, m, hm, hne⟩ := PiecewiseShift.simpleClosed_iff_hasDerivAt.mp h
  have hcut := opposite_endpoint_tests hk hb h.1 hfix hm.continuousAt
  refine ⟨R, hfix, ?_, m, hm, hne⟩
  have pos (i : Fin k) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hn : B i t y ≠ 0) :
      0 < B i t y * C i t y := by
    rcases hc with he | ⟨he, hp⟩
    · rw [he, ← sq]
      exact sq_pos_of_ne_zero hn
    · rw [he]
      exact mul_pos (hp i t ht y) one_pos
  filter_upwards [hrel, hcut] with z hz hends
  obtain ⟨v, u, hv₀, hvk, legs⟩ := hz
  refine ⟨v, u, hv₀, hvk, fun i => ⟨(legs i).1, (legs i).2.1, ?_, (legs i).2.2.2⟩⟩
  intro t ht j hj
  dsimp only
  rcases (F.L_p_eq_zero_iff i j ht).mp hj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [F.s_p]
    exact pos _ ht ((legs _).2.2.1 t ht)
  · -- At the start of a side, also test the preceding side at time one.
    rw [← F.p_one_eq_p_zero j, F.s_p, (legs (nextIndex j)).1]
    have ht₁ := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    apply pos j ht₁
    rcases nextIndex_cases j with hstep | ⟨hlast, hfirst⟩
    · rw [hstep, ← (legs j).2.1]
      exact (legs j).2.2.1 1 ht₁
    · rw [hfirst, hv₀]
      exact hends.1 j hlast
  · -- At the end of a side, also test the following side at time zero.
    rw [F.p_one_eq_p_zero i, F.s_p, (legs i).2.1]
    have ht₀ := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    apply pos (nextIndex i) ht₀
    rcases nextIndex_cases i with hstep | ⟨hlast, hfirst⟩
    · rw [← hstep, ← (legs (nextIndex i)).1]
      exact (legs (nextIndex i)).2.2.1 0 ht₀
    · rw [hlast, hvk]
      exact hends.2 (nextIndex i) hfirst

end Periodic.PolygonFlow
