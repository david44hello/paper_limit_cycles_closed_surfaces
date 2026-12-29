-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Transversal
public import Periodic.Reversal

@[expose] public section
noncomputable section

open Set Topology
namespace Periodic

open PolygonFlow

/-- A periodic curve solving the equation on one closed period solves it everywhere.
At zero the derivative from the left is the translated terminal velocity. -/
private theorem periodic_path_of_Icc {V : Field} {γ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t) :
    IsPath V γ := by
  have hleft : HasDerivWithinAt γ (V (γ 0)) (Icc (-T) 0) 0 := by
    have shift : MapsTo (fun t => t + T) (Icc (-T) 0) (Icc 0 T) := by
      intro t ht
      exact ⟨neg_le_iff_add_nonneg.mp ht.1, add_le_of_nonpos_left ht.2⟩
    have ds : HasDerivWithinAt (fun t => t + T) 1 (Icc (-T) 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).add_const T).hasDerivWithinAt
    have d := (hd _ (shift (right_mem_Icc.mpr (neg_nonpos.mpr hT.le)))).scomp 0 ds shift
    simpa only [Function.comp_def, one_smul, hper _] using d
  have hzero : HasDerivAt γ (V (γ 0)) 0 := by
    apply (hleft.union (hd 0 (left_mem_Icc.mpr hT.le))).hasDerivAt
    rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le]
    exact Icc_mem_nhds (neg_lt_zero.mpr hT) hT
  have hlocal : ∀ t ∈ Ico 0 T, HasDerivAt γ (V (γ t)) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact hzero
    · exact (hd t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht₀ ht.2)
  -- Translate the derivative at the representative in the first period.
  intro t
  have d := hlocal _ (toIcoMod_mem_Ico' hT t)
  simpa only [toIcoMod, hper.sub_zsmul_eq] using
    d.comp_sub_const t (toIcoDiv hT 0 t • T)

/-- A closed passage from the section has least period equal to its duration. -/
theorem passage_closed_orbit {V : Field} {p : Plane} {U S : Set Plane}
    (h : Passage V p p U S) (hp : p ∈ U) : Orbit V S := by
  obtain ⟨T, γ, hT, hγ₀, hγT, hd, hmiss, him⟩ := h
  let η := γ ∘ toIcoMod hT 0
  have hper : Function.Periodic η T := (toIcoMod_periodic hT 0).comp γ
  have hη₀ : η 0 = p := by simpa only [η, Function.comp_apply, toIcoMod_apply_left] using hγ₀
  have heq : EqOn η γ (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · rw [he]
      exact hper.eq.trans (hη₀.trans hγT.symm)
    · apply congrArg γ
      exact (toIcoMod_eq_self hT).mpr ⟨ht.1, by rwa [zero_add]⟩
  refine ⟨p, T, η, periodic_path_of_Icc hT hper ?_, hη₀, ⟨hT, hper, ?_⟩, ?_⟩
  · intro t ht
    rw [heq ht]
    exact (hd t ht).congr_of_mem heq ht
  · intro t ht hreturn
    apply hmiss t ht
    rwa [← heq (Ioo_subset_Icc_self ht), hreturn, hη₀]
  · rw [← him]
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, Ico_subset_Icc_self (toIcoMod_mem_Ico' hT t), rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, heq ht⟩

/-- Move the time origin to a specified point without changing the orbit image. -/
private theorem path_through_orbit_point {V : Field} {p : Plane} {A : Set Plane}
    (hA : Orbit V A) (hp : p ∈ A) : ∃ γ, IsPath V γ ∧ γ 0 = p ∧ range γ = A := by
  obtain ⟨_, _, γ, hγ, _, _, rfl⟩ := hA
  obtain ⟨a, rfl⟩ := hp
  refine ⟨fun t => γ (t + a), fun t => (hγ (t + a)).comp_add_const t a, ?_, ?_⟩
  · simp only [zero_add]
  · exact (Equiv.addRight a).surjective.range_comp γ

/-- A passage starting on a periodic orbit ends on that orbit. -/
theorem passage_mem {V : Field} {p q : Plane} {U S A : Set Plane}
    (hV : ContDiff ℝ 1 V) (hA : Orbit V A) (hp : p ∈ A)
    (h : Passage V p q U S) : q ∈ A := by
  obtain ⟨η, hη, hη₀, him⟩ := path_through_orbit_point hA hp
  obtain ⟨T, γ, hT, hγ₀, hγT, hd, _, _⟩ := h
  have cγ : ContinuousOn γ (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have cη : ContinuousOn η (Icc 0 T) := fun t _ => (hη t).continuousAt.continuousWithinAt
  -- Local Lipschitz bounds suffice on the compact union of the two arcs.
  let B := γ '' Icc 0 T ∪ η '' Icc 0 T
  have hB : IsCompact B := (isCompact_Icc.image_of_continuousOn cγ).union
    (isCompact_Icc.image_of_continuousOn cη)
  obtain ⟨K, hK⟩ := hV.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  have heq : EqOn γ η (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => B)
      (fun _ _ => hK) cγ ?_ ?_ cη (fun t _ => (hη t).hasDerivWithinAt) ?_ (hγ₀.trans hη₀.symm)
    · exact fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩
    · exact fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩
  rw [← him]
  exact ⟨T, (heq (right_mem_Icc.mpr hT.le)).symm.trans hγT⟩

/-- Two periodic orbits sharing a point coincide by uniqueness of the shifted paths. -/
theorem orbit_unique {V : Field} {p : Plane} {S A : Set Plane}
    (hV : ContDiff ℝ 1 V) (hA : Orbit V A) (hS : Orbit V S)
    (hp : p ∈ A) (hp' : p ∈ S) : A = S := by
  obtain ⟨γ, hγ, hγ₀, himγ⟩ := path_through_orbit_point hA hp
  obtain ⟨η, hη, hη₀, himη⟩ := path_through_orbit_point hS hp'
  rw [← himγ, ← himη, Reversal.path_unique hV hγ hη (hγ₀.trans hη₀.symm)]

end Periodic
