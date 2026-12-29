-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped NNReal

namespace Periodic

/-- If two scalar solutions meet, forward uniqueness makes them agree from
that time on. In particular, their initial order cannot be reversed. -/
private theorem solutions_ordered {f : Scalar} {K : ℝ≥0} {u v : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith K (f t))
    (hu : Solves f 0 1 u) (hv : Solves f 0 1 v) (h₀ : u 0 ≤ v 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ v t := by
  have cu : ContinuousOn u (Icc 0 1) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 1) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  intro t ht
  by_contra! hrev
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, heq⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) (cu.mono hsub) (cv.mono hsub) h₀ hrev.le
  have hst : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have hco : Ico s t ⊆ Icc (0 : ℝ) 1 := Ico_subset_Icc_self.trans hst
  have hagree : EqOn u v (Icc s t) :=
    ODE_solution_unique_of_mem_Icc_right (v := f) (s := fun _ => univ)
      (fun r hr => (hf r (hco hr)).lipschitzOnWith)
      (cu.mono hst) (fun r hr => (hu r (hco hr)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (cv.mono hst) (fun r hr => (hv r (hco hr)).hasDerivWithinAt) (fun _ _ => mem_univ _) heq
  exact hrev.ne' (hagree (right_mem_Icc.mpr hs.2))

/-- Projecting the state onto a compact interval gives a bounded, uniformly
Lipschitz field on a larger time interval. Solving there gives two-sided
derivatives at both endpoints of the unit interval. -/
private theorem clamped_solutions {f : Scalar} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {a b : ℝ} (hab : a ≤ b) :
    ∃ (g : Scalar) (K : ℝ≥0), (∀ t, EqOn (g t) (f t) (Icc a b)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith K (g t)) ∧
      ∀ x : ℝ, ∃ u : ℝ → ℝ, Solves g 0 1 u ∧ u 0 = x := by
  let clip : ℝ → ℝ := fun y => projIcc a b hab y
  let g : Scalar := fun t y => f t (clip y)
  have hclip : LipschitzWith 1 clip := by
    simpa only [one_mul] using! (LipschitzWith.subtypeVal _).comp (LipschitzWith.projIcc hab)
  have hbox : IsCompact (Icc (-1 : ℝ) 2 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hbox
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hlip (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 2) : LipschitzWith K (g t) := by
    have hpair : LipschitzWith 1 (fun y => (t, clip y)) := by
      simpa only [one_mul] using! (LipschitzWith.prodMk_left t).comp hclip
    apply lipschitzOnWith_univ.mp
    simpa only [mul_one] using! hK.comp (hpair.lipschitzOnWith (s := univ))
      (fun y _ => ⟨ht, (projIcc a b hab y).property⟩)
  have hlo : (-1 : ℝ) < 0 := by norm_num
  have hhi : (1 : ℝ) < 2 := by norm_num
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 := Icc_subset_Icc hlo.le hhi.le
  refine ⟨g, K, ?_, fun t ht => hlip t (hsub ht), fun x => ?_⟩
  · intro t y hy
    simp only [g, clip, projIcc_of_mem hab hy]
  · let t₀ : Icc (-1 : ℝ) 2 := ⟨0, by norm_num⟩
    let L := C.toNNReal
    have hpic : IsPicardLindelof g t₀ x (L * 2) 0 L K := by
      refine ⟨fun t ht => (hlip t ht).lipschitzOnWith, ?_, ?_, ?_⟩
      · intro y _
        exact (hf.continuous.comp (continuous_id.prodMk (continuous_const (y := clip y)))).continuousOn
      · intro t ht y _
        exact (hC (t, clip y) ⟨ht, (projIcc a b hab y).property⟩).trans (le_coe_toNNReal C)
      · norm_num [t₀]
    obtain ⟨u, hu₀, hu⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨u, fun t ht => ?_, hu₀⟩
    exact (hu t (hsub ht)).hasDerivAt (Icc_mem_nhds (hlo.trans_le ht.1) (ht.2.trans_lt hhi))

/-- The domain of the time-one map is an interval. The two bounding graphs
fit in one compact state interval, where the projected field agrees with
the original field. Order preservation keeps every intermediate solution there. -/
private theorem solution_between {f : Scalar} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {u v : ℝ → ℝ} (hu : Solves f 0 1 u) (hv : Solves f 0 1 v) :
    ∀ x ∈ Icc (u 0) (v 0), ∃ w : ℝ → ℝ, Solves f 0 1 w ∧ w 0 = x := by
  have cu : ContinuousOn u (Icc 0 1) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 1) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hcompact := (isCompact_Icc.image_of_continuousOn cu).union
    (isCompact_Icc.image_of_continuousOn cv)
  obtain ⟨a, ha⟩ := hcompact.bddBelow
  obtain ⟨b, hb⟩ := hcompact.bddAbove
  have huI : MapsTo u (Icc 0 1) (Icc a b) := fun t ht =>
    ⟨ha (Or.inl ⟨t, ht, rfl⟩), hb (Or.inl ⟨t, ht, rfl⟩)⟩
  have hvI : MapsTo v (Icc 0 1) (Icc a b) := fun t ht =>
    ⟨ha (Or.inr ⟨t, ht, rfl⟩), hb (Or.inr ⟨t, ht, rfl⟩)⟩
  have h₀ := huI (left_mem_Icc.mpr zero_le_one)
  obtain ⟨g, K, heq, hlip, hex⟩ := clamped_solutions hf (h₀.1.trans h₀.2)
  have hgu : Solves g 0 1 u := by
    intro t ht
    rw [heq t (huI ht)]
    exact hu t ht
  have hgv : Solves g 0 1 v := by
    intro t ht
    rw [heq t (hvI ht)]
    exact hv t ht
  intro x hx
  obtain ⟨w, hw, hw₀⟩ := hex x
  have hlow := solutions_ordered hlip hgu hw (hx.1.trans_eq hw₀.symm)
  have hhigh := solutions_ordered hlip hw hgv (hw₀.trans_le hx.2)
  refine ⟨w, fun t ht => ?_, hw₀⟩
  have hwI : w t ∈ Icc a b :=
    ⟨(huI ht).1.trans (hlow t ht), (hhigh t ht).trans (hvI ht).2⟩
  rw [← heq t hwI]
  exact hw t ht

private theorem smooth_coefficient {d : ℕ} {A : ℝ → ℝ} (hA : Poly d A) :
    ContDiff ℝ 1 A := by
  obtain ⟨p, _, hp⟩ := hA
  rw [show A = fun t => p.eval t from funext hp]
  exact p.contDiff_aeval (𝕜 := ℝ) 1

/-- A compact interval of positive initial values in the domain of the
Abel return map contains all the selected simple fixed points in its interior. -/
theorem scalar_interval {d N : ℕ} {A B : ℝ → ℝ} (hA : Poly d A) (hB : Poly d B)
    (hN : 2 ≤ N) (hp : ManyPositive (abel A B) 1 N) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧
      (∀ x ∈ Icc l r, ∃ u : ℝ → ℝ, Solves (abel A B) 0 1 u ∧ u 0 = x) ∧
      ∃ z : Fin N → ℝ, Function.Injective z ∧
        ∀ i, z i ∈ Ioo l r ∧ Simple (abel A B) 1 (z i) := by
  obtain ⟨u, hinj, hu⟩ := hp
  let z := fun i => u i 0
  have hs (i : Fin N) : Simple (abel A B) 1 (z i) := (hu i).2.2.2
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image z hne
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image z hne
  -- The two local return maps supply solutions just outside the selected range.
  have hi : 0 < z i := (hu i).2.2.1 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨_, _, hleft, _⟩ := (hs i).2
  obtain ⟨_, _, hright, _⟩ := (hs j).2
  obtain ⟨l, hli, hl, v, hv, hv₀, _⟩ := ((eventually_gt_nhds hi).and hleft).exists_lt
  obtain ⟨r, hjr, w, hw, hw₀, _⟩ := hright.exists_gt
  have hlr := hli.trans_le (hmin j (Finset.mem_univ j)) |>.trans hjr
  refine ⟨l, r, hl, hlr, ?_, z, hinj, fun k => ⟨⟨?_, ?_⟩, hs k⟩⟩
  · have hf : ContDiff ℝ 1 (Function.uncurry (abel A B)) :=
      (((smooth_coefficient hA).comp contDiff_fst).mul (contDiff_snd.pow 3)).add
        (((smooth_coefficient hB).comp contDiff_fst).mul (contDiff_snd.pow 2))
    rw [← hv₀, ← hw₀]
    exact solution_between hf hv hw
  · exact hli.trans_le (hmin k (Finset.mem_univ k))
  · exact (hmax k (Finset.mem_univ k)).trans_lt hjr

end Periodic
