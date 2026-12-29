-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- A single representative of time works for all functions of period `T`. -/
theorem periodic_reduce {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ s ∈ Icc 0 T, ∀ v : ℝ → ℝ, Function.Periodic v T → v t = v s := by
  have hs := toIcoMod_mem_Ico' hT t
  refine ⟨toIcoMod hT 0 t, ⟨hs.1, hs.2.le⟩, fun v hv => ?_⟩
  exact (hv.sub_zsmul_eq (x := t) (toIcoDiv hT 0 t)).symm

/-- Matching endpoint derivatives give a derivative at zero for the periodic extension.
On the interval to the left of zero we use the translate ending at `T`. -/
private theorem hasDerivAt_zero_of_periodic {u v : ℝ → ℝ} {T d : ℝ} (hT : 0 < T)
    (hv : Function.Periodic v T) (heq : EqOn v u (Icc 0 T))
    (h₀ : HasDerivAt u d 0) (h₁ : HasDerivAt u d T) : HasDerivAt v d 0 := by
  have hright : HasDerivWithinAt v d (Icc 0 T) 0 :=
    h₀.hasDerivWithinAt.congr_of_mem (fun _ hx => heq hx) ⟨le_rfl, hT.le⟩
  have hshift : HasDerivAt (fun x => u (x + T)) d 0 :=
    HasDerivAt.comp_add_const 0 T (by simpa only [zero_add] using h₁)
  have hleft : HasDerivWithinAt v d (Icc (-T) 0) 0 := by
    refine hshift.hasDerivWithinAt.congr_of_mem ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    intro x hx
    exact (hv x).symm.trans (heq ⟨neg_le_iff_add_nonneg.mp hx.1, add_le_of_nonpos_left hx.2⟩)
  apply (hleft.union hright).hasDerivAt
  rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le]
  exact Icc_mem_nhds (neg_lt_zero.mpr hT) hT

/-- A closed solution of a time-periodic equation extends to a periodic solution on
the whole real line, taking only values attained on the original closed interval. -/
theorem extend_closed {g : Scalar} {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ∀ x, Function.Periodic (fun t => g t x) T)
    (hu : Solves g 0 T u) (hc : u T = u 0) :
    ∃ v : ℝ → ℝ, EqOn v u (Icc 0 T) ∧ Function.Periodic v T ∧
      (∀ t, HasDerivAt v (g t (v t)) t) ∧ ∀ t : ℝ, ∃ s ∈ Icc 0 T, v t = u s := by
  let v := u ∘ toIcoMod hT 0
  have hv : Function.Periodic v T := (toIcoMod_periodic hT 0).comp u
  have heq : EqOn v u (Icc 0 T) := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact hv.eq.trans ((congrArg u (toIcoMod_apply_left hT 0)).trans hc.symm)
    · exact congrArg u ((toIcoMod_eq_self hT).mpr ⟨hs.1, by simpa only [zero_add] using hlt⟩)
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivAt v (g s (v s)) s := by
    intro s hs
    have hmem : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    rw [heq hmem]
    rcases hs.1.eq_or_lt with rfl | hpos
    · have hend := hu T ⟨hT.le, le_rfl⟩
      rw [hc, show g T (u 0) = g 0 (u 0) from (hg (u 0)).eq] at hend
      exact hasDerivAt_zero_of_periodic hT hv heq (hu 0 hmem) hend
    · exact ((hu s hmem).hasDerivWithinAt.congr_of_mem (fun _ hx => heq hx) hmem).hasDerivAt
        (Icc_mem_nhds hpos hs.2)
  refine ⟨v, heq, hv, ?_, ?_⟩
  · intro t
    -- Translation by an integral number of periods preserves both sides of the equation.
    let n := toIcoDiv hT 0 t
    have hs : t - n • T ∈ Ico 0 T := toIcoMod_mem_Ico' hT t
    have hd := (hderiv _ hs).comp_sub_const t (n • T)
    have htime : g (t - n • T) (v t) = g t (v t) := (hg (v t)).sub_zsmul_eq n
    simpa only [(hv.zsmul n).sub_eq, htime] using hd
  · intro t
    obtain ⟨s, hs, hred⟩ := periodic_reduce hT t
    exact ⟨s, hs, (hred v hv).trans (heq hs)⟩

end Periodic
