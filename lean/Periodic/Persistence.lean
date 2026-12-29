-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Perturb
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open RigidPath

theorem exponent_congr {g : Scalar} {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ}
    (h : EqOn u v (Icc 0 T)) : exponent g T u = exponent g T v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT.le]
  intro t ht
  simp only [h ht]

/-- Each simple periodic path continues on a branch. The radius window
is uniform in time because the continued scalar paths are bounded. -/
theorem single_branch {G : Family} {T : ℝ} {U : Motion} {u : ℝ → ℝ}
    (hT : 0 < T) (he : EqOn (U (0,u 0)) u (Icc 0 T))
    (ha : AnalyticAt ℝ (Function.uncurry (displacement U T)) (0,u 0))
    (hv : ∀ᶠ z in 𝓝 ((0,u 0) : Plane), ValidMotion G T U z)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 ((0,u 0) : Plane), ∀ t ∈ Icc 0 T, |U z t| ≤ C)
    (hp : u T = u 0) (hd : exponent (G 0) T u ≠ 0)
    {l h : ℝ} (hl : 0 ≤ l) (hl' : l < 1) (hh : 1 < h) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝 0) (𝓝 (u 0)) ∧
      ∀ᶠ p in 𝓝 (0:ℝ), ∃ v, Solves (G p) 0 T v ∧ v 0 = b p ∧ v T = v 0 ∧
        exponent (G p) T v ≠ 0 ∧ ∀ t ∈ Icc 0 T, 0 < 1+p*v t ∧ √(1+p*v t) ∈ Ioo l h := by
  have hz : displacement U T 0 (u 0) = 0 :=
    sub_eq_zero.mpr ((he (right_mem_Icc.mpr hT.le)).trans hp)
  have hn : deriv (displacement U T 0) (u 0) ≠ 0 := by
    have h0 : ValidMotion G T U (0,u 0) := hv.self_of_nhds
    rw [h0.2.2.deriv, exponent_congr hT he, sub_ne_zero]
    exact fun heq => hd (Real.exp_injective (heq.trans Real.exp_zero.symm))
  obtain ⟨b, hlim, hroot⟩ := root_branch ha hz hn
  obtain ⟨C, hC, hbound⟩ := hb
  have hzlim : Tendsto (fun p => (p,b p)) (𝓝 0) (𝓝 ((0,u 0) : Plane)) :=
    tendsto_id.prodMk_nhds hlim
  have small : ∀ᶠ p : ℝ in 𝓝 0, |p| * C < min (1-l^2) (h^2-1) := by
    have hlt : |(0:ℝ)| * C < min (1-l^2) (h^2-1) := by
      rw [abs_zero, zero_mul]; exact lt_min (by nlinarith) (by nlinarith)
    exact (continuousAt_id.abs.mul continuousAt_const).eventually (gt_mem_nhds hlt)
  refine ⟨b,hlim,?_⟩
  filter_upwards [hroot, hzlim.eventually hv, hzlim.eventually hbound,small] with p hroot hpv hpc hs
  let v := U (p,b p)
  have heq : v 0 = b p := hpv.1
  have hne : exponent (G p) T v ≠ 0 := by
    intro hcon
    apply hroot.2
    exact hpv.2.2.deriv.trans (by change exp (exponent (G p) T v) - 1 = 0; simp [hcon])
  refine ⟨v, hpv.2.1, heq, (sub_eq_zero.mp hroot.1).trans heq.symm, hne, ?_⟩
  intro t ht
  have hmul : |p * v t| ≤ |p| * C := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpc t ht) (abs_nonneg _)
  obtain ⟨hm,hp'⟩ := abs_lt.mp (hmul.trans_lt (lt_min_iff.mp hs).1)
  obtain ⟨_,hu⟩ := abs_lt.mp (hmul.trans_lt (lt_min_iff.mp hs).2)
  have hpos : 0 < 1+p*v t := by nlinarith [sq_nonneg l]
  exact ⟨hpos, (Real.lt_sqrt hl).mpr (by linarith),
    (Real.sqrt_lt hpos.le (by linarith)).mpr (by linarith)⟩

def AnnularPath (g : Scalar) (ε l h x : ℝ) : Prop :=
  ∃ v, Solves g 0 turn v ∧ v 0 = x ∧ v turn = v 0 ∧ exponent g turn v ≠ 0 ∧
    ∀ t ∈ Icc 0 turn, 0 < 1+ε*v t ∧ √(1+ε*v t) ∈ Ioo l h

theorem radial_persistence (flow : AnalyticIVP) {n d N : ℕ}
    {A : Fin (n+1) → Scalar} (hA : ∀ j, Deg 1 d (A j))
    (hs : Many (SimplePath (F A 0) turn) N)
    {l h : ℝ} (hl : 0 ≤ l) (hl' : l < 1) (hh : 1 < h) :
    ∃ ε : ℝ, 0 < ε ∧ Many (AnnularPath (F A ε) ε l h) N := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨U,hU⟩ := flow (F A) turn turn_pos
  have single (i : Fin N) : ∃ b : ℝ → ℝ, Tendsto b (𝓝 0) (𝓝 (x i)) ∧
      ∀ᶠ p in 𝓝 (0:ℝ), AnnularPath (F A p) p l h (b p) := by
    obtain ⟨u, hu, he, hc,hd⟩ := hx' i
    obtain ⟨heq,ha,hv,hb,_⟩ := hU u hu
      (fun t _ => analyticF hA 0 t (u t) (by simp))
    rw [← he]
    exact single_branch turn_pos heq ha hv hb (hc.trans he.symm) hd hl hl' hh
  choose b hb hb' using single
  have hpairs : ∀ᶠ p in 𝓝 (0:ℝ), ∀ i j, i ≠ j → b i p ≠ b j p := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have ht : Tendsto (fun p => b i p - b j p) (𝓝 0) (𝓝 (x i - x j)) := (hb i).sub (hb j)
    exact (ht.eventually_ne (sub_ne_zero.mpr (hx.ne he))).mono fun _ hi _ => sub_ne_zero.mp hi
  have hnear := (hpairs.and (eventually_all.mpr hb')).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨ε, ⟨hin,he⟩, hε⟩ := (hnear.and eventually_mem_nhdsWithin).exists
  exact ⟨ε, hε, fun i => b i ε, fun i j h => Classical.byContradiction fun ne => hin i j ne h, he⟩

end Periodic
