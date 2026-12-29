-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Polygon
@[expose] public section
noncomputable section

/-!
# Domination by incident sides

The scalar argument is independent of the planar point. Normalizing the omitted
products gives weights in a compact cube. The relation that all products of a
weight with its own side equation agree persists in the limit, even at a vertex
where the original denominator may vanish.
-/

open Set Filter Topology
namespace Periodic.Corner
open Periodic.Polygon

variable {k : ℕ} (L s : Fin k → Affine) (P B C : Fin k → Scalar)

/-- Strict side inequalities, with no choice of parametrization. -/
def inside : Set Plane := {z | ∀ i, 0 < L i z.1 z.2}

/-- A boundary point may have any nonempty collection of incident sides. -/
def OnBoundary (z : Plane) : Prop :=
  (∀ i, 0 ≤ L i z.1 z.2) ∧ ∃ i, L i z.1 z.2 = 0

def weightSum (z : Plane) : ℝ := ∑ i, W L i z.1 z.2

def weight (z : Plane) (i : Fin k) : ℝ := W L i z.1 z.2 / weightSum L z

variable {L} {z z₀ : Plane} {u₀ : ℝ}

theorem W_pos (hz : z ∈ inside L) (i : Fin k) : 0 < W L i z.1 z.2 :=
  Finset.prod_pos fun j _ => hz j

theorem weightSum_pos [Nonempty (Fin k)] (hz : z ∈ inside L) : 0 < weightSum L z :=
  Finset.sum_pos (fun i _ => W_pos hz i) Finset.univ_nonempty

theorem weight_pos (hz : z ∈ inside L) (i : Fin k) : 0 < weight L z i := by
  let : Nonempty (Fin k) := ⟨i⟩
  exact div_pos (W_pos hz i) (weightSum_pos hz)

theorem sum_weight [Nonempty (Fin k)] (hz : z ∈ inside L) : ∑ i, weight L z i = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (weightSum_pos hz).ne'

theorem weight_le_one (hz : z ∈ inside L) (i : Fin k) : weight L z i ≤ 1 := by
  let : Nonempty (Fin k) := ⟨i⟩
  rw [← sum_weight hz]
  exact Finset.single_le_sum (fun j _ => (weight_pos hz j).le) (Finset.mem_univ i)

/-- The common value is H divided by the sum of omitted products. -/
theorem mul_weight_eq (L : Fin k → Affine) (z : Plane) (i j : Fin k) :
    L i z.1 z.2 * weight L z i = L j z.1 z.2 * weight L z j := by
  unfold weight
  rw [← mul_div_assoc, ← mul_div_assoc, ← H_eq_mul_W, ← H_eq_mul_W]

theorem weight_le_ratio (hz : z ∈ inside L) (i j : Fin k) :
    weight L z i ≤ L j z.1 z.2 / L i z.1 z.2 := by
  rw [le_div_iff₀ (hz i), mul_comm, mul_weight_eq L z i j]
  exact mul_le_of_le_one_right (hz j).le (weight_le_one hz j)

/-- A nonincident side loses all its weight as one approaches the boundary. -/
theorem tendsto_weight_zero (h₀ : OnBoundary L z₀) {i : Fin k}
    (hi : L i z₀.1 z₀.2 ≠ 0) :
    Tendsto (fun z => weight L z i) (𝓝[inside L] z₀) (𝓝 0) := by
  obtain ⟨j, hj⟩ := h₀.2
  have hr := ((L j).hasFDerivAt z₀).continuousAt.div
    ((L i).hasFDerivAt z₀).continuousAt hi
  have hlim : Tendsto (fun z : Plane => L j z.1 z.2 / L i z.1 z.2)
      (𝓝[inside L] z₀) (𝓝 0) := by
    simpa only [Pi.div_apply, hj, zero_div] using!
      (hr.continuousWithinAt (s := inside L)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (mem_of_superset self_mem_nhdsWithin fun _ hz => (weight_pos hz i).le)
    (mem_of_superset self_mem_nhdsWithin fun _ hz => weight_le_ratio hz i j)

/-- All the mass concentrates on the incident indices together. -/
theorem tendsto_sum_weight_incident (h₀ : OnBoundary L z₀) :
    Tendsto (fun z => ∑ i with L i z₀.1 z₀.2 = 0, weight L z i)
      (𝓝[inside L] z₀) (𝓝 1) := by
  let : Nonempty (Fin k) := ⟨h₀.2.choose⟩
  let S := Finset.univ.filter fun i => L i z₀.1 z₀.2 = 0
  have hr : Tendsto (fun z => ∑ i ∈ Sᶜ, weight L z i) (𝓝[inside L] z₀) (𝓝 0) := by
    have h := tendsto_finsetSum (f := fun i z => weight L z i) (a := fun _ => (0 : ℝ))
      Sᶜ fun i hi => tendsto_weight_zero h₀ (i := i) (by simpa [S] using hi)
    simpa using h
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  rw [sub_zero] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact sub_eq_of_eq_add ((sum_weight hz).symm.trans (Finset.sum_add_sum_compl S _).symm)

/-! ## Independent weights in the rational expression -/

variable (L)

/-- The denominator evaluated with arbitrary weights. -/
def weightedD (w : Fin k → ℝ) (z : Plane) (r : ℝ) : ℝ :=
  ∑ i, w i * C i (s i z.1 z.2) r * B i (s i z.1 z.2) r

/-- The numerator evaluated with the same weights. -/
def weightedOmega (w : Fin k → ℝ) (z : Plane) (r : ℝ) : Plane :=
  ∑ i, (w i * C i (s i z.1 z.2) r * P i (s i z.1 z.2) r) • (s i).slope

def weightedAlpha (w : Fin k → ℝ) (z : Plane) (r : ℝ) : Plane :=
  (weightedD s B C w z r)⁻¹ • weightedOmega s P C w z r

def normalizedD (z : Plane) (r : ℝ) : ℝ := D L s B C z r / weightSum L z

theorem normalizedD_eq (z : Plane) (r : ℝ) :
    normalizedD L s B C z r = weightedD s B C (weight L z) z r := by
  unfold normalizedD D weightedD
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold sideTerm weight
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]

theorem weightedOmega_eq (z : Plane) (r : ℝ) :
    weightedOmega s P C (weight L z) z r = (weightSum L z)⁻¹ • omega L s P C z r := by
  unfold weightedOmega omega
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  unfold sideTerm weight
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_inv_mul]

/-- The cancellation is an equality of functions in the scalar variable.
In particular, taking scalar derivatives does not differentiate the weights. -/
theorem alpha_eq_weightedAlpha {L : Fin k → Affine} [Nonempty (Fin k)] (hz : z ∈ inside L) :
    alpha L s P B C z = weightedAlpha s P B C (weight L z) z := by
  funext r
  rw [weightedAlpha, ← normalizedD_eq, weightedOmega_eq, normalizedD, inv_div,
    div_eq_mul_inv, mul_comm, mul_smul, smul_inv_smul₀ (weightSum_pos hz).ne']
  rfl

/-! ## Compactness of the possible limiting weights -/

private abbrev Args (k : ℕ) := (Fin k → ℝ) × Plane × ℝ

/-- The algebraic relations satisfied by the normalized weights. -/
private def relations : Set (Args k) :=
  {q | (∑ i, q.1 i) = 1 ∧ ∀ i j,
    L i q.2.1.1 q.2.1.2 * q.1 i = L j q.2.1.1 q.2.1.2 * q.1 j}

private theorem isClosed_relations : IsClosed (relations L) := by
  simp only [relations, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  unfold Affine.eval dot
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- Over the boundary these relations cut out exactly the simplex supported
on the incident indices. No limit ratio of two incident factors is needed. -/
private def lifted (K : Set (Plane × ℝ)) : Set (Args k) :=
  (Icc 0 1 ×ˢ K) ∩ relations L

variable {L s P B C} {K : Set (Plane × ℝ)}

private theorem compact_lifted (L : Fin k → Affine) (hK : IsCompact K) :
    IsCompact (lifted L K) :=
  (isCompact_Icc.prod hK).inter_right (isClosed_relations L)

/-- Intersect the neighborhood of the compact cube over K with that of the
closed relations. Both contain the lifted interior points eventually. -/
private theorem tendsto_lifted (L : Fin k → Affine) [Nonempty (Fin k)] (hK : IsCompact K) :
    Tendsto (fun x : Plane × ℝ => (weight L x.1, x))
      (𝓝ˢ K ⊓ 𝓟 (inside L ×ˢ univ)) (𝓝ˢ (lifted L K)) := by
  unfold lifted
  rw [(isClosed_Icc.prod hK.isClosed).nhdsSet_inter_eq (isClosed_relations L),
    isCompact_Icc.nhdsSet_prod_eq hK, tendsto_inf]
  constructor
  · refine Tendsto.prodMk ?_ (tendsto_id'.mpr inf_le_left)
    apply Tendsto.mono_right _ principal_le_nhdsSet
    rw [tendsto_principal, eventually_inf_principal]
    exact Eventually.of_forall fun x hx =>
      ⟨fun i => (weight_pos hx.1 i).le, fun i => weight_le_one hx.1 i⟩
  · apply Tendsto.mono_right _ principal_le_nhdsSet
    rw [tendsto_principal, eventually_inf_principal]
    exact Eventually.of_forall fun x hx => ⟨sum_weight hx.1, mul_weight_eq L x.1⟩

/-- The sign condition is imposed only on incident sides. -/
def IncidentPositive (L s : Fin k → Affine) (B C : Fin k → Scalar) (x : Plane × ℝ) : Prop :=
  ∀ i, L i x.1.1 x.1.2 = 0 → 0 < B i (s i x.1.1 x.1.2) x.2 * C i (s i x.1.1 x.1.2) x.2

/-- Taking C equal to B allows either sign of the incident denominators. -/
theorem incidentPositive_self {x : Plane × ℝ}
    (h : ∀ i, L i x.1.1 x.1.2 = 0 → B i (s i x.1.1 x.1.2) x.2 ≠ 0) :
    IncidentPositive L s B B x := by
  intro i hi
  rw [← sq]
  exact sq_pos_of_ne_zero (h i hi)

theorem incidentPositive_one {x : Plane × ℝ}
    (h : ∀ i, L i x.1.1 x.1.2 = 0 → 0 < B i (s i x.1.1 x.1.2) x.2) :
    IncidentPositive L s B 1 x :=
  fun i hi => mul_pos (h i hi) one_pos

private theorem weightedD_pos {q : Args k} (hq : q ∈ lifted L K)
    (h₀ : OnBoundary L q.2.1) (hpos : IncidentPositive L s B C q.2) :
    0 < weightedD s B C q.1 q.2.1 q.2.2 := by
  obtain ⟨j, hj⟩ := h₀.2
  have term (i : Fin k) (hi : q.1 i ≠ 0) :
      0 < q.1 i * C i (s i q.2.1.1 q.2.1.2) q.2.2 * B i (s i q.2.1.1 q.2.1.2) q.2.2 := by
    have heq := hq.2.2 i j
    rw [hj, zero_mul] at heq
    have hLi := (mul_eq_zero.mp heq).resolve_right hi
    rw [mul_assoc, mul_comm (C i _ _)]
    exact mul_pos (lt_of_le_of_ne (hq.1.1.1 i) (Ne.symm hi)) (hpos i hLi)
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · by_cases hi : q.1 i = 0
    · simp [hi]
    · exact (term i hi).le
  · obtain ⟨i, hi, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hq.2.1.trans_ne one_ne_zero)
    exact ⟨i, hi, term i hwi⟩

/-- Joint continuity is needed just at the indicated side arguments. -/
def SideContinuousAt (s : Fin k → Affine) (F : Fin k → Scalar) (x : Plane × ℝ) : Prop :=
  ∀ i, ContinuousAt (Function.uncurry (F i)) (s i x.1.1 x.1.2, x.2)

private theorem continuousAt_side {q : Args k} {F : Fin k → Scalar}
    (hF : SideContinuousAt s F q.2) (i : Fin k) :
    ContinuousAt (fun a : Args k => F i (s i a.2.1.1 a.2.1.2) a.2.2) q := by
  refine (hF i).comp (f := fun a : Args k => (s i a.2.1.1 a.2.1.2, a.2.2)) ?_
  unfold Affine.eval dot
  fun_prop

private theorem continuousAt_weightedD {q : Args k}
    (hB : SideContinuousAt s B q.2) (hC : SideContinuousAt s C q.2) :
    ContinuousAt (fun a : Args k => weightedD s B C a.1 a.2.1 a.2.2) q := by
  unfold ContinuousAt weightedD
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi : ContinuousAt (fun a : Args k => a.1 i) q := by fun_prop
  exact ((hi.mul (continuousAt_side hC i)).mul (continuousAt_side hB i)).tendsto

/-- A uniform positive margin holds in an interior neighborhood of a compact
set of boundary data, including points incident to several sides. -/
theorem normalizedD_lower_bound_compact [Nonempty (Fin k)] (hK : IsCompact K)
    (h₀ : ∀ x ∈ K, OnBoundary L x.1)
    (hB : ∀ x ∈ K, SideContinuousAt s B x) (hC : ∀ x ∈ K, SideContinuousAt s C x)
    (hpos : ∀ x ∈ K, IncidentPositive L s B C x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝ˢ K, x.1 ∈ inside L →
      c ≤ normalizedD L s B C x.1 x.2 ∧ 0 < D L s B C x.1 x.2 := by
  let f := fun a : Args k => weightedD s B C a.1 a.2.1 a.2.2
  have hf (q) (hq : q ∈ lifted L K) : ContinuousAt f q :=
    continuousAt_weightedD (hB _ hq.1.2) (hC _ hq.1.2)
  obtain ⟨d, hd, hmin⟩ := (compact_lifted L hK).exists_forall_le'
    (f := f) (fun q hq => (hf q hq).continuousWithinAt) (a := 0)
    (fun q hq => weightedD_pos hq (h₀ _ hq.1.2) (hpos _ hq.1.2))
  obtain ⟨c, hc, hcd⟩ := exists_between hd
  have hh : ∀ᶠ q in 𝓝ˢ (lifted L K), c < f q :=
    eventually_nhdsSet_iff_forall.mpr fun q hq =>
      (hf q hq).tendsto.eventually_const_lt (hcd.trans_le (hmin q hq))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_inf_principal.mp ((tendsto_lifted L hK).eventually hh)] with x hx hz
  have h : c < normalizedD L s B C x.1 x.2 := by
    rw [normalizedD_eq]
    exact hx ⟨hz, mem_univ _⟩
  refine ⟨h.le, ?_⟩
  have h' := (lt_div_iff₀ (weightSum_pos hz)).mp (hc.trans h)
  simpa only [zero_mul] using h'

/-- The pointwise form allows simultaneous variation of the point and scalar. -/
theorem normalizedD_lower_bound (h₀ : OnBoundary L z₀)
    (hB : SideContinuousAt s B (z₀, u₀)) (hC : SideContinuousAt s C (z₀, u₀))
    (hpos : IncidentPositive L s B C (z₀, u₀)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝[inside L ×ˢ univ] (z₀, u₀),
      c ≤ normalizedD L s B C x.1 x.2 ∧ 0 < D L s B C x.1 x.2 := by
  let : Nonempty (Fin k) := ⟨h₀.2.choose⟩
  obtain ⟨c, hc, h⟩ := normalizedD_lower_bound_compact (K := {(z₀, u₀)})
    (L := L) (s := s) (B := B) (C := C) isCompact_singleton
    (by simpa) (by simpa) (by simpa) (by simpa)
  rw [nhdsSet_singleton] at h
  exact ⟨c, hc, eventually_nhdsWithin_iff.mpr (h.mono fun _ hx hz => hx hz.1)⟩

theorem eventually_D_pos (h₀ : OnBoundary L z₀)
    (hB : SideContinuousAt s B (z₀, u₀)) (hC : SideContinuousAt s C (z₀, u₀))
    (hpos : IncidentPositive L s B C (z₀, u₀)) :
    ∀ᶠ x in 𝓝[inside L ×ˢ univ] (z₀, u₀), 0 < D L s B C x.1 x.2 := by
  obtain ⟨_, _, h⟩ := normalizedD_lower_bound h₀ hB hC hpos
  exact h.mono fun _ hx => hx.2

/-! ## Bounds for the one-form -/

private theorem continuousAt_weightedAlpha {q : Args k}
    (hP : SideContinuousAt s P q.2) (hB : SideContinuousAt s B q.2)
    (hC : SideContinuousAt s C q.2) (hD : weightedD s B C q.1 q.2.1 q.2.2 ≠ 0) :
    ContinuousAt (fun a : Args k => weightedAlpha s P B C a.1 a.2.1 a.2.2) q := by
  refine ((continuousAt_weightedD hB hC).inv₀ hD).smul ?_
  unfold ContinuousAt weightedOmega
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi : ContinuousAt (fun a : Args k => a.1 i) q := by fun_prop
  exact (((hi.mul (continuousAt_side hC i)).mul (continuousAt_side hP i)).smul
    continuousAt_const).tendsto

/-- Enlarge the bound on the compact set to obtain a bound on a neighborhood. -/
private theorem bound_near_lifted [Nonempty (Fin k)] {E : Type} [NormedAddCommGroup E]
    {f : Args k → E} (hK : IsCompact K) (hf : ∀ q ∈ lifted L K, ContinuousAt f q) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝ˢ K, x.1 ∈ inside L → ‖f (weight L x.1, x)‖ ≤ M := by
  obtain ⟨m, hm⟩ := (compact_lifted L hK).exists_bound_of_continuousOn
    (f := f) (fun q hq => (hf q hq).continuousWithinAt)
  obtain ⟨M, hM⟩ := exists_gt (max 0 m)
  have hh : ∀ᶠ q in 𝓝ˢ (lifted L K), ‖f q‖ < M :=
    eventually_nhdsSet_iff_forall.mpr fun q hq =>
      (hf q hq).norm.tendsto.eventually_lt_const
        (((hm q hq).trans (le_max_right _ _)).trans_lt hM)
  refine ⟨M, (le_max_left _ _).trans_lt hM, ?_⟩
  filter_upwards [eventually_inf_principal.mp ((tendsto_lifted L hK).eventually hh)] with x hx hz
  exact (hx ⟨hz, mem_univ _⟩).le

/-- Continuity at the side arguments suffices to bound the one-form itself. -/
theorem alpha_bound_compact [Nonempty (Fin k)] (hK : IsCompact K)
    (h₀ : ∀ x ∈ K, OnBoundary L x.1)
    (hP : ∀ x ∈ K, SideContinuousAt s P x) (hB : ∀ x ∈ K, SideContinuousAt s B x)
    (hC : ∀ x ∈ K, SideContinuousAt s C x) (hpos : ∀ x ∈ K, IncidentPositive L s B C x) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝ˢ K, x.1 ∈ inside L → ‖alpha L s P B C x.1 x.2‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := bound_near_lifted (L := L) hK
    (f := fun a => weightedAlpha s P B C a.1 a.2.1 a.2.2)
    (fun q hq => continuousAt_weightedAlpha (hP _ hq.1.2) (hB _ hq.1.2) (hC _ hq.1.2)
      (weightedD_pos hq (h₀ _ hq.1.2) (hpos _ hq.1.2)).ne')
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with x hx hz
  rw [alpha_eq_weightedAlpha s P B C hz]
  exact hx hz

theorem alpha_bound (h₀ : OnBoundary L z₀) (hP : SideContinuousAt s P (z₀, u₀))
    (hB : SideContinuousAt s B (z₀, u₀)) (hC : SideContinuousAt s C (z₀, u₀))
    (hpos : IncidentPositive L s B C (z₀, u₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝[inside L ×ˢ univ] (z₀, u₀),
      ‖alpha L s P B C x.1 x.2‖ ≤ M := by
  let : Nonempty (Fin k) := ⟨h₀.2.choose⟩
  obtain ⟨M, hM, h⟩ := alpha_bound_compact (K := {(z₀, u₀)})
    (L := L) (s := s) (P := P) (B := B) (C := C) isCompact_singleton
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
  rw [nhdsSet_singleton] at h
  exact ⟨M, hM, eventually_nhdsWithin_iff.mpr (h.mono fun _ hx hz => hx hz.1)⟩

/-! ## Scalar derivatives -/

/-- Joint regularity of a list at the indicated side arguments. -/
def SideC2At (s : Fin k → Affine) (F : Fin k → Scalar) (x : Plane × ℝ) : Prop :=
  ∀ i, ContDiffAt ℝ 2 (Function.uncurry (F i)) (s i x.1.1 x.1.2, x.2)

theorem SideC2At.continuousAt {x : Plane × ℝ} (h : SideC2At s P x) :
    SideContinuousAt s P x := fun i => (h i).continuousAt

theorem sideC2At_one (s : Fin k → Affine) (x : Plane × ℝ) : SideC2At s 1 x :=
  fun _ => contDiffAt_const (c := (1 : ℝ))

/-- Weighted polynomial degree in particular gives joint smoothness. -/
theorem contDiff_of_deg {d : ℕ} {F : Scalar} (h : Deg k d F) (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry F) := by
  induction h with
  | const => exact contDiff_const
  | fst => exact contDiff_fst
  | snd => exact contDiff_snd
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | mono _ _ hf => exact hf

theorem sideC2At_of_deg {d : ℕ} (h : ∀ i, Deg k d (P i)) (s : Fin k → Affine)
    (x : Plane × ℝ) : SideC2At s P x :=
  fun i => (contDiff_of_deg (h i) 2).contDiffAt

private theorem contDiffAt_side {q : Args k} {F : Fin k → Scalar}
    (hF : SideC2At s F q.2) (i : Fin k) :
    ContDiffAt ℝ 2 (fun a : Args k => F i (s i a.2.1.1 a.2.1.2) a.2.2) q := by
  refine (hF i).comp q (f := fun a : Args k => (s i a.2.1.1 a.2.1.2, a.2.2)) ?_
  unfold Affine.eval dot
  fun_prop

private theorem contDiffAt_weightedD {q : Args k}
    (hB : SideC2At s B q.2) (hC : SideC2At s C q.2) :
    ContDiffAt ℝ 2 (fun a : Args k => weightedD s B C a.1 a.2.1 a.2.2) q := by
  unfold weightedD
  refine ContDiffAt.sum fun i _ => ?_
  have hi : ContDiffAt ℝ 2 (fun a : Args k => a.1 i) q := by fun_prop
  exact (hi.mul (contDiffAt_side hC i)).mul (contDiffAt_side hB i)

private theorem contDiffAt_weightedAlpha {q : Args k}
    (hP : SideC2At s P q.2) (hB : SideC2At s B q.2) (hC : SideC2At s C q.2)
    (hD : weightedD s B C q.1 q.2.1 q.2.2 ≠ 0) :
    ContDiffAt ℝ 2 (fun a : Args k => weightedAlpha s P B C a.1 a.2.1 a.2.2) q := by
  suffices h : ContDiffAt ℝ 2 (fun a : Args k => weightedOmega s P C a.1 a.2.1 a.2.2) q from
    ((contDiffAt_weightedD hB hC).inv hD).smul h
  unfold weightedOmega
  refine ContDiffAt.sum fun i _ => ?_
  have hi : ContDiffAt ℝ 2 (fun a : Args k => a.1 i) q := by fun_prop
  exact ((hi.mul (contDiffAt_side hC i)).mul (contDiffAt_side hP i)).smul contDiffAt_const

/-- Differentiate only in the last coordinate, holding both the weights
and the planar point fixed. -/
private def partialU (f : Args k → Plane) (q : Args k) : Plane :=
  deriv (fun r => f (q.1, q.2.1, r)) q.2.2

private theorem contDiffAt_partialU {m n : WithTop ℕ∞} {q : Args k} {f : Args k → Plane}
    (hf : ContDiffAt ℝ n f q) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialU f) q := by
  let g := fun (a : Args k) (r : ℝ) => f (a.1, a.2.1, r)
  have hg : ContDiffAt ℝ n (Function.uncurry g) (q, q.2.2) :=
    hf.comp _ (f := fun p : Args k × ℝ => (p.1.1, p.1.2.1, p.2)) (by fun_prop)
  have hd : ContDiffAt ℝ m (fun a : Args k => fderiv ℝ (g a) a.2.2) q :=
    hg.fderiv (g := fun a : Args k => a.2.2) (by fun_prop) hmn
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem continuousAt_derivatives {q : Args k} {f : Args k → Plane}
    (hf : ContDiffAt ℝ 2 f q) :
    ContinuousAt (fun a => (f a, partialU f a, partialU (partialU f) a)) q := by
  have h₁ := contDiffAt_partialU (m := 1) hf (by norm_num)
  have h₂ := contDiffAt_partialU (m := 0) h₁ (by norm_num)
  exact hf.continuousAt.prodMk_nhds (h₁.continuousAt.prodMk_nhds h₂.continuousAt)

/-- A common bound for both coefficients and their first two scalar derivatives.
The scalar slices are genuinely twice continuously differentiable throughout
the indicated interior neighborhood. -/
theorem alpha_deriv_bounds_compact [Nonempty (Fin k)] (hK : IsCompact K)
    (h₀ : ∀ x ∈ K, OnBoundary L x.1)
    (hP : ∀ x ∈ K, SideC2At s P x) (hB : ∀ x ∈ K, SideC2At s B x)
    (hC : ∀ x ∈ K, SideC2At s C x) (hpos : ∀ x ∈ K, IncidentPositive L s B C x) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝ˢ K, x.1 ∈ inside L →
      ContDiffAt ℝ 2 (alpha L s P B C x.1) x.2 ∧
      ‖alpha L s P B C x.1 x.2‖ ≤ M ∧
      ‖deriv (alpha L s P B C x.1) x.2‖ ≤ M ∧
      ‖deriv (deriv (alpha L s P B C x.1)) x.2‖ ≤ M := by
  let f := fun a : Args k => weightedAlpha s P B C a.1 a.2.1 a.2.2
  have hf (q) (hq : q ∈ lifted L K) : ContDiffAt ℝ 2 f q :=
    contDiffAt_weightedAlpha (hP _ hq.1.2) (hB _ hq.1.2) (hC _ hq.1.2)
      (weightedD_pos hq (h₀ _ hq.1.2) (hpos _ hq.1.2)).ne'
  have hs : ∀ᶠ q in 𝓝ˢ (lifted L K), ContDiffAt ℝ 2 f q :=
    eventually_nhdsSet_iff_forall.mpr fun q hq => (hf q hq).eventually (by norm_num)
  obtain ⟨M, hM, h⟩ := bound_near_lifted (L := L) hK
    (f := fun a => (f a, partialU f a, partialU (partialU f) a))
    (fun q hq => continuousAt_derivatives (hf q hq))
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, eventually_inf_principal.mp ((tendsto_lifted L hK).eventually hs)]
    with x hx hsx hz
  rw [alpha_eq_weightedAlpha s P B C hz]
  constructor
  · exact (hsx ⟨hz, mem_univ _⟩).comp x.2
      (f := fun r => (weight L x.1, x.1, r)) (by fun_prop)
  · have hb := hx hz
    rw [Prod.norm_def, max_le_iff] at hb
    have hd := hb.2
    rw [Prod.norm_def, max_le_iff] at hd
    exact ⟨hb.1, hd⟩

theorem alpha_deriv_bounds (h₀ : OnBoundary L z₀) (hP : SideC2At s P (z₀, u₀))
    (hB : SideC2At s B (z₀, u₀)) (hC : SideC2At s C (z₀, u₀))
    (hpos : IncidentPositive L s B C (z₀, u₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝[inside L ×ˢ univ] (z₀, u₀),
      ContDiffAt ℝ 2 (alpha L s P B C x.1) x.2 ∧
      ‖alpha L s P B C x.1 x.2‖ ≤ M ∧
      ‖deriv (alpha L s P B C x.1) x.2‖ ≤ M ∧
      ‖deriv (deriv (alpha L s P B C x.1)) x.2‖ ≤ M := by
  let : Nonempty (Fin k) := ⟨h₀.2.choose⟩
  obtain ⟨M, hM, h⟩ := alpha_deriv_bounds_compact (K := {(z₀, u₀)})
    (L := L) (s := s) (P := P) (B := B) (C := C) isCompact_singleton
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
  rw [nhdsSet_singleton] at h
  exact ⟨M, hM, eventually_nhdsWithin_iff.mpr (h.mono fun _ hx hz => hx hz.1)⟩

/-! ## Joint limits on an open side -/

private def rawArgs (L : Fin k → Affine) (x : Plane × ℝ) : Args k :=
  (fun i => W L i x.1.1 x.1.2, x)

private theorem continuous_rawArgs (L : Fin k → Affine) : Continuous (rawArgs L) := by
  unfold rawArgs W Affine.eval dot
  fun_prop

variable {i : Fin k}

/-- On an open side the unnormalized weights are already regular and the
limit holds for unrestricted joint approach in the ambient product. -/
theorem tendsto_alpha_on_side (hi : L i z₀.1 z₀.2 = 0)
    (hL : ∀ j, j ≠ i → L j z₀.1 z₀.2 ≠ 0)
    (hP : SideContinuousAt s P (z₀, u₀)) (hB : SideContinuousAt s B (z₀, u₀))
    (hC : SideContinuousAt s C (z₀, u₀))
    (hBi : B i (s i z₀.1 z₀.2) u₀ ≠ 0) (hCi : C i (s i z₀.1 z₀.2) u₀ ≠ 0) :
    Tendsto (Function.uncurry (alpha L s P B C)) (𝓝 (z₀, u₀))
      (𝓝 ((P i (s i z₀.1 z₀.2) u₀ / B i (s i z₀.1 z₀.2) u₀) • (s i).slope)) := by
  have hD := D_ne_zero_on_side L s B C z₀ u₀ hi hL hBi hCi
  rw [← alpha_on_side L s P B C z₀ u₀ hi hD]
  have hf := continuousAt_weightedAlpha (q := rawArgs L (z₀, u₀)) hP hB hC hD
  have h := hf.comp (f := rawArgs L) (x := (z₀, u₀)) (continuous_rawArgs L).continuousAt
  exact h.tendsto

/-- The first two scalar derivatives have the corresponding side limits.
The side identity holds on a whole scalar neighborhood, so it may be
differentiated there. -/
theorem tendsto_alpha_derivs_on_side (hi : L i z₀.1 z₀.2 = 0)
    (hL : ∀ j, j ≠ i → L j z₀.1 z₀.2 ≠ 0)
    (hP : SideC2At s P (z₀, u₀)) (hB : SideC2At s B (z₀, u₀))
    (hC : SideC2At s C (z₀, u₀))
    (hBi : B i (s i z₀.1 z₀.2) u₀ ≠ 0) (hCi : C i (s i z₀.1 z₀.2) u₀ ≠ 0) :
    let g := fun r => (P i (s i z₀.1 z₀.2) r / B i (s i z₀.1 z₀.2) r) • (s i).slope
    Tendsto (fun x : Plane × ℝ => deriv (alpha L s P B C x.1) x.2) (𝓝 (z₀, u₀))
      (𝓝 (deriv g u₀)) ∧
    Tendsto (fun x : Plane × ℝ => deriv (deriv (alpha L s P B C x.1)) x.2) (𝓝 (z₀, u₀))
      (𝓝 (deriv (deriv g) u₀)) := by
  intro g
  have hD := D_ne_zero_on_side L s B C z₀ u₀ hi hL hBi hCi
  have hDc : ContinuousAt (D L s B C z₀) u₀ :=
    (continuousAt_weightedD (q := rawArgs L (z₀, u₀)) hB.continuousAt hC.continuousAt).comp
      (f := fun r => rawArgs L (z₀, r)) ((continuous_rawArgs L).comp (by fun_prop)).continuousAt
  have heq : alpha L s P B C z₀ =ᶠ[𝓝 u₀] g :=
    (hDc.eventually_ne hD).mono fun r hr => alpha_on_side L s P B C z₀ r hi hr
  rw [← heq.deriv_eq, ← heq.deriv.deriv_eq]
  have hf := contDiffAt_weightedAlpha (q := rawArgs L (z₀, u₀)) hP hB hC hD
  have h := (continuousAt_derivatives hf).comp (f := rawArgs L) (x := (z₀, u₀))
    (continuous_rawArgs L).continuousAt
  exact ⟨h.snd.fst.tendsto, h.snd.snd.tendsto⟩

end Periodic.Corner
