-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Transversal
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.PolygonFlow

/-- Integrating the positive multiplier gives the elapsed time along a single arc. -/
private theorem passage_of_arc {V : Field} {U : Set Plane} {γ : ℝ → Plane}
    (hγ : ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < a s ∧ HasDerivAt γ (a s • V (γ s)) s)
    (hU : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ U) :
    Passage V (γ 0) (γ 1) U (γ '' Icc 0 1) := by
  obtain ⟨a, ha, hd⟩ := hγ
  -- Constant extension at either end lets us differentiate the inverse even at the endpoints.
  let b := fun s => a (projIcc (0 : ℝ) 1 zero_le_one s)
  have hb : Continuous b :=
    (continuousOn_iff_continuous_domRestrict.mp ha).comp continuous_projIcc
  have hbpos : ∀ s, 0 < b s :=
    fun s => (hd _ (projIcc (0 : ℝ) 1 zero_le_one s).property).1
  have hba : EqOn b a (Icc 0 1) := by
    intro s hs
    simp only [b, projIcc_of_mem zero_le_one hs]
  let τ := fun s => ∫ x in (0 : ℝ)..s, b x
  have hτ : ∀ s, HasStrictDerivAt τ (b s) s := fun s => hb.integral_hasStrictDerivAt 0 s
  have hm : StrictMono τ := strictMono_of_hasDerivAt_pos (fun s => (hτ s).hasDerivAt) hbpos
  have hzero : τ 0 = 0 := intervalIntegral.integral_same
  have hc : Continuous τ := continuous_iff_continuousAt.mpr fun s => (hτ s).hasDerivAt.continuousAt
  have him : τ '' Icc 0 1 = Icc 0 (τ 1) := by
    rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotone.monotoneOn _), hzero]
  let σ := Function.invFun τ
  have hinv : Function.LeftInverse σ τ := Function.leftInverse_invFun hm.injective
  refine ⟨τ 1, γ ∘ σ, hzero ▸ hm zero_lt_one, ?_, congrArg γ (hinv 1), ?_, ?_, ?_⟩
  · exact congrArg γ (by simpa only [hzero] using hinv 0)
  · intro t ht
    rw [← him] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hi : HasDerivAt σ (a s)⁻¹ (τ s) := by
      rw [← hba hs]
      exact ((hτ s).to_local_left_inverse (hbpos s).ne' (Eventually.of_forall hinv)).hasDerivAt
    have hγs := hd (σ (τ s)) (by rw [hinv s]; exact hs)
    simpa only [Function.comp_apply, hinv s, smul_smul, inv_mul_cancel₀ (hd s hs).1.ne', one_smul]
      using (hγs.2.scomp (τ s) hi).hasDerivWithinAt (s := Icc 0 (τ 1))
  · intro t ht
    have ht' : t ∈ τ '' Icc 0 1 := him.symm ▸ Ioo_subset_Icc_self ht
    obtain ⟨s, _, rfl⟩ := ht'
    rw [Function.comp_apply, hinv s]
    exact hU s ⟨hm.lt_iff_lt.mp (hzero.symm ▸ ht.1), hm.lt_iff_lt.mp ht.2⟩
  · rw [← him, ← image_comp]
    exact image_congr fun s _ => congrArg γ (hinv s)

/-- A derivative condition on a closed interval holds within it also at exterior points,
where the within filter is empty. This lets us take unions without isolating the join. -/
private theorem derivWithinAt_Icc {f : ℝ → Plane} {V : Field} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (V (f t)) (Icc a b) t) (t : ℝ) :
    HasDerivWithinAt f (V (f t)) (Icc a b) t := by
  by_cases ht : t ∈ Icc a b
  · exact hd t ht
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr <|
      HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

/-- Concatenation takes the union of the images. The common endpoint now lies
strictly inside the time interval, so it must miss the section. -/
private theorem Passage.append {V : Field} {p r q : Plane} {U S R : Set Plane}
    (h₁ : Passage V p r U S) (h₂ : Passage V r q U R) (hr : r ∉ U) :
    Passage V p q U (S ∪ R) := by
  obtain ⟨A, γ, hA, hγ₀, hγA, dγ, uγ, imγ⟩ := h₁
  obtain ⟨B, δ, hB, hδ₀, hδB, dδ, uδ, imδ⟩ := h₂
  let shift := fun t => t - A
  have hshift : MapsTo shift (Icc A (A + B)) (Icc 0 B) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have imShift : shift '' Icc A (A + B) = Icc 0 B := by
    refine subset_antisymm hshift.image_subset ?_
    rintro t ⟨hl, hu⟩
    exact ⟨A + t, ⟨le_add_of_nonneg_right hl, by gcongr⟩, add_sub_cancel_left A t⟩
  let f := fun t => if t ≤ A then γ t else δ (shift t)
  have left : EqOn f γ (Icc 0 A) := fun _ ht => ite_eq_left ht.2
  have right : EqOn f (δ ∘ shift) (Icc A (A + B)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simp [f, shift, hγA, hδ₀]
    · exact ite_eq_right h.not_ge
  have hAB := le_add_of_nonneg_right (a := A) hB.le
  refine ⟨A + B, f, add_pos hA hB, (left (left_mem_Icc.mpr hA.le)).trans hγ₀, ?_, ?_, ?_, ?_⟩
  · rw [right (right_mem_Icc.mpr hAB), Function.comp_apply]
    simpa only [shift, add_sub_cancel_left] using hδB
  · intro t _
    -- The field fixes the same derivative on the two sides of the common endpoint.
    rw [← Icc_union_Icc_eq_Icc hA.le hAB]
    apply HasDerivWithinAt.union
    · refine derivWithinAt_Icc ?_ t
      intro s hs
      rw [left hs]
      exact (dγ s hs).congr_of_mem left hs
    · refine derivWithinAt_Icc ?_ t
      intro s hs
      rw [right hs]
      have ds : HasDerivWithinAt shift 1 (Icc A (A + B)) s :=
        ((hasDerivAt_id' s).sub_const A).hasDerivWithinAt
      have hd := (dδ (shift s) (hshift hs)).scomp s ds hshift
      rw [one_smul] at hd
      exact hd.congr_of_mem right hs
  · intro t ht
    rcases lt_trichotomy t A with h | rfl | h
    · rw [left ⟨ht.1.le, h.le⟩]
      exact uγ t ⟨ht.1, h⟩
    · rw [left (right_mem_Icc.mpr hA.le), hγA]
      exact hr
    · rw [right ⟨h.le, ht.2.le⟩]
      exact uδ (shift t) ⟨sub_pos.mpr h, sub_lt_iff_lt_add'.mpr ht.2⟩
  · rw [← Icc_union_Icc_eq_Icc hA.le hAB, image_union, image_congr left, image_congr right,
      image_comp, imShift, imγ, imδ]

/-- A nonempty finite traversal gives a positive-time passage with exactly the
prescribed image and no intermediate hit of the section. -/
theorem Traversal.passage {k : ℕ} (hk : 0 < k) {V : Field} {p q : Plane} {U : Set Plane}
    {γ : Fin k → ℝ → Plane} (h : Traversal V p q U γ) :
    Passage V p q U (⋃ i, γ i '' Icc 0 1) := by
  induction k generalizing p with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    obtain ⟨harc, hp, hq, hjoin, hU⟩ := h
    have first : Passage V p (γ 0 1) U (γ 0 '' Icc 0 1) := by
      rw [← hp 0 rfl]
      refine passage_of_arc (harc 0) ?_
      intro t ht hu
      rcases hU 0 t (Ioo_subset_Icc_self ht) hu with h | h
      · exact ht.1.ne' h.2
      · exact ht.2.ne h.2
    rw [iUnion_fin_add_one_eq_iUnion_succ]
    by_cases hzero : k = 0
    · subst k
      rw [hq 0 rfl] at first
      simpa using first
    -- The remaining arcs start at the end of the first, a point outside the section.
    apply first.append
    · apply ih (Nat.pos_of_ne_zero hzero) (γ := fun i => γ i.succ)
      refine ⟨fun i => harc i.succ, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact (hjoin 0 i.succ (by simp [hi])).symm
      · intro i hi
        exact hq i.succ (congrArg Nat.succ hi)
      · intro i j hij
        exact hjoin i.succ j.succ (congrArg Nat.succ hij)
      · intro i t ht hu
        rcases hU i.succ t ht hu with h | h
        · exact (Nat.succ_ne_zero _ h.1).elim
        · exact Or.inr ⟨Nat.succ.inj h.1, h.2⟩
    · intro hu
      rcases hU 0 1 (right_mem_Icc.mpr zero_le_one) hu with h | h
      · exact one_ne_zero h.2
      · exact hzero (Nat.succ.inj h.1).symm

end Periodic.PolygonFlow
