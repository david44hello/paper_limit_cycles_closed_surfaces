-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory

namespace Periodic.ArcScale

/-- A solution on a closed arc has the appropriate one-sided derivatives at its ends. -/
def SolvesOn (F : Scalar) (X : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt X (F t (X t)) I t

/-- State derivative of the field, evaluated along a graph. -/
def stateDeriv (F : Scalar) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (F t) (X t)

/-- Oriented integral of the coefficient of the scalar variational equation. -/
def exponent (F : Scalar) (X : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, stateDeriv F X t

/-- Physical time at local time s. The sign of c determines the direction of traversal. -/
def nodeTime (t₀ c s : ℝ) : ℝ := t₀ + c * s

/-- Local time at physical time t. -/
def localTime (t₀ c t : ℝ) : ℝ := (t - t₀) / c

/-- Field in the local time variable. -/
def scaled (F : Scalar) (t₀ c : ℝ) : Scalar :=
  fun s z => c * F (nodeTime t₀ c s) z

variable {F : Scalar} {X Y : ℝ → ℝ} {t₀ c a b : ℝ}

@[simp] theorem localTime_nodeTime (hc : c ≠ 0) (s : ℝ) :
    localTime t₀ c (nodeTime t₀ c s) = s := by
  simp [localTime, nodeTime, hc]

@[simp] theorem nodeTime_localTime (hc : c ≠ 0) (t : ℝ) :
    nodeTime t₀ c (localTime t₀ c t) = t := by
  simp [localTime, nodeTime, mul_div_cancel₀ _ hc]

theorem nodeTime_image (t₀ c a b : ℝ) :
    nodeTime t₀ c '' uIcc a b = uIcc (nodeTime t₀ c a) (nodeTime t₀ c b) := by
  have h : ContinuousOn (nodeTime t₀ c) (uIcc a b) := by
    unfold nodeTime
    fun_prop
  rcases le_total 0 c with hc | hc
  · exact h.image_uIcc_of_monotoneOn fun _ _ _ _ hst =>
      add_le_add_right (mul_le_mul_of_nonneg_left hst hc) t₀
  · exact h.image_uIcc_of_antitoneOn fun _ _ _ _ hst =>
      add_le_add_right (mul_le_mul_of_nonpos_left hst hc) t₀

theorem nodeTime_mapsTo (t₀ c a b : ℝ) :
    MapsTo (nodeTime t₀ c) (uIcc a b) (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b)) :=
  mapsTo_iff_image_subset.mpr (nodeTime_image t₀ c a b).subset

theorem localTime_mapsTo (hc : c ≠ 0) :
    MapsTo (localTime t₀ c) (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b)) (uIcc a b) := by
  rw [← nodeTime_image]
  rintro _ ⟨s, hs, rfl⟩
  rwa [localTime_nodeTime hc]

/-- Changing from physical to local time pulls the entire state range back. -/
theorem range_pullback (X : ℝ → ℝ) (t₀ c a b : ℝ) :
    (X ∘ nodeTime t₀ c) '' uIcc a b =
      X '' uIcc (nodeTime t₀ c a) (nodeTime t₀ c b) := by
  rw [← nodeTime_image, image_image]
  rfl

theorem range_pushforward (Y : ℝ → ℝ) (t₀ a b : ℝ) (hc : c ≠ 0) :
    (Y ∘ localTime t₀ c) '' uIcc (nodeTime t₀ c a) (nodeTime t₀ c b) = Y '' uIcc a b := by
  rw [← range_pullback]
  simp [Function.comp_def, hc]

/-- The chain rule in the direction of the shot. -/
theorem SolvesOn.pullback (h : SolvesOn F X (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b))) :
    SolvesOn (scaled F t₀ c) (X ∘ nodeTime t₀ c) (uIcc a b) := by
  intro s hs
  have hd : HasDerivAt (nodeTime t₀ c) c s := by
    simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul c).const_add t₀
  have hm := nodeTime_mapsTo t₀ c a b
  exact ((h _ (hm hs)).comp s hd.hasDerivWithinAt hm).congr_deriv (mul_comm _ _)

/-- Inverse time substitution, valid also when the physical endpoints are decreasing. -/
theorem SolvesOn.pushforward (hc : c ≠ 0) (h : SolvesOn (scaled F t₀ c) Y (uIcc a b)) :
    SolvesOn F (Y ∘ localTime t₀ c) (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b)) := by
  intro t ht
  have hd : HasDerivAt (localTime t₀ c) (1 / c) t :=
    ((hasDerivAt_id' t).sub_const t₀).div_const c
  have hm := localTime_mapsTo (t₀ := t₀) (a := a) (b := b) hc
  apply ((h _ (hm ht)).comp t hd.hasDerivWithinAt hm).congr_deriv
  simp only [scaled, nodeTime_localTime hc, Function.comp_apply]
  field_simp

/-- The substitutions are mutually inverse on solutions, including the endpoint data. -/
def solutionEquiv (F : Scalar) (t₀ : ℝ) (hab : a < b) (hc : c ≠ 0) :
    {Y // SolvesOn (scaled F t₀ c) Y (Icc a b)} ≃
      {X // SolvesOn F X (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b))} where
  toFun Y := ⟨Y.val ∘ localTime t₀ c, SolvesOn.pushforward hc (by
    rw [uIcc_of_lt hab]
    exact Y.property)⟩
  invFun X := ⟨X.val ∘ nodeTime t₀ c, by
    rw [← uIcc_of_lt hab]
    exact X.property.pullback⟩
  left_inv Y := Subtype.ext (funext fun s => congrArg Y.val (localTime_nodeTime hc s))
  right_inv X := Subtype.ext (funext fun t => congrArg X.val (nodeTime_localTime hc t))

/-- Differentiability in the state variable transfers in both directions. -/
theorem hasDerivAt_scaled_iff {s z D : ℝ} (hc : c ≠ 0) :
    HasDerivAt (scaled F t₀ c s) (c * D) z ↔ HasDerivAt (F (nodeTime t₀ c s)) D z := by
  constructor
  · intro h
    simpa only [scaled, inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
  · exact fun h => h.const_mul c

/-- The time factor multiplies the actual derivative in the state variable. -/
theorem stateDeriv_scaled (F : Scalar) (X : ℝ → ℝ) (t₀ c s : ℝ) :
    stateDeriv (scaled F t₀ c) (X ∘ nodeTime t₀ c) s =
      c * stateDeriv F X (nodeTime t₀ c s) :=
  deriv_const_mul_field c

/-- In an oriented integral the signed factor c cancels the change of variables. -/
theorem exponent_pullback (F : Scalar) (X : ℝ → ℝ) (t₀ c a b : ℝ) :
    exponent (scaled F t₀ c) (X ∘ nodeTime t₀ c) a b =
      exponent F X (nodeTime t₀ c a) (nodeTime t₀ c b) := by
  unfold exponent
  simp_rw [stateDeriv_scaled]
  rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.smul_integral_comp_add_mul (stateDeriv F X) c t₀

theorem exponent_pushforward (F : Scalar) (Y : ℝ → ℝ) (t₀ a b : ℝ) (hc : c ≠ 0) :
    exponent F (Y ∘ localTime t₀ c) (nodeTime t₀ c a) (nodeTime t₀ c b) =
      exponent (scaled F t₀ c) Y a b := by
  rw [← exponent_pullback]
  simp [Function.comp_def, hc]

/-- Integrability of the variational coefficient is equivalent in both time variables. -/
theorem integrable_pullback_iff (F : Scalar) (X : ℝ → ℝ) (t₀ a b : ℝ) (hc : c ≠ 0) :
    IntervalIntegrable (stateDeriv (scaled F t₀ c) (X ∘ nodeTime t₀ c)) volume a b ↔
      IntervalIntegrable (stateDeriv F X) volume (nodeTime t₀ c a) (nodeTime t₀ c b) := by
  let f := stateDeriv F X
  have hadd : IntervalIntegrable (fun u => f (t₀ + u)) volume (c * a) (c * b) ↔
      IntervalIntegrable f volume (nodeTime t₀ c a) (nodeTime t₀ c b) := by
    simpa only [nodeTime, add_sub_cancel_left] using
      (IntervalIntegrable.comp_add_left_iff (f := f) (c := t₀)
        (a := nodeTime t₀ c a) (b := nodeTime t₀ c b) (by simp))
  have hmul : IntervalIntegrable (fun s => f (nodeTime t₀ c s)) volume a b ↔
      IntervalIntegrable (fun u => f (t₀ + u)) volume (c * a) (c * b) := by
    simpa only [nodeTime, mul_div_cancel_left₀ _ hc] using
      (IntervalIntegrable.comp_mul_left_iff (f := fun u => f (t₀ + u))
        (a := c * a) (b := c * b) hc (by simp) (by simp))
  rw [← hadd, ← hmul, show stateDeriv (scaled F t₀ c) (X ∘ nodeTime t₀ c) =
    fun s => c * f (nodeTime t₀ c s) from funext (stateDeriv_scaled F X t₀ c)]
  constructor
  · intro h
    simpa only [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
  · exact fun h => h.const_mul c

theorem integrable_pushforward_iff (F : Scalar) (Y : ℝ → ℝ) (t₀ a b : ℝ) (hc : c ≠ 0) :
    IntervalIntegrable (stateDeriv F (Y ∘ localTime t₀ c)) volume
        (nodeTime t₀ c a) (nodeTime t₀ c b) ↔
      IntervalIntegrable (stateDeriv (scaled F t₀ c) Y) volume a b := by
  rw [← integrable_pullback_iff F _ t₀ a b hc]
  simp [Function.comp_def, hc]

/-- Realize a solution of the rescaled equation on its physical time interval. -/
theorem toOriginal (hab : a < b) (hc : c ≠ 0) (h : SolvesOn (scaled F t₀ c) Y (Icc a b)) :
    ∃ X, SolvesOn F X (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b)) ∧
      X (nodeTime t₀ c a) = Y a ∧ X (nodeTime t₀ c b) = Y b ∧
      X '' uIcc (nodeTime t₀ c a) (nodeTime t₀ c b) = Y '' Icc a b ∧
      exponent F X (nodeTime t₀ c a) (nodeTime t₀ c b) = exponent (scaled F t₀ c) Y a b ∧
      (IntervalIntegrable (stateDeriv F X) volume (nodeTime t₀ c a) (nodeTime t₀ c b) ↔
        IntervalIntegrable (stateDeriv (scaled F t₀ c) Y) volume a b) ∧
      ∀ s, X (nodeTime t₀ c s) = Y s := by
  rw [← uIcc_of_lt hab] at h ⊢
  refine ⟨Y ∘ localTime t₀ c, h.pushforward hc, ?_, ?_, range_pushforward Y t₀ a b hc,
    exponent_pushforward F Y t₀ a b hc, integrable_pushforward_iff F Y t₀ a b hc, ?_⟩ <;>
    simp [hc]

/-- Read a physical solution in local time, with the initial value at s = a. -/
theorem toScaled (hab : a < b) (hc : c ≠ 0)
    (h : SolvesOn F X (uIcc (nodeTime t₀ c a) (nodeTime t₀ c b))) :
    ∃ Y, SolvesOn (scaled F t₀ c) Y (Icc a b) ∧
      Y a = X (nodeTime t₀ c a) ∧ Y b = X (nodeTime t₀ c b) ∧
      Y '' Icc a b = X '' uIcc (nodeTime t₀ c a) (nodeTime t₀ c b) ∧
      exponent (scaled F t₀ c) Y a b = exponent F X (nodeTime t₀ c a) (nodeTime t₀ c b) ∧
      (IntervalIntegrable (stateDeriv (scaled F t₀ c) Y) volume a b ↔
        IntervalIntegrable (stateDeriv F X) volume (nodeTime t₀ c a) (nodeTime t₀ c b)) ∧
      ∀ t, Y (localTime t₀ c t) = X t := by
  rw [← uIcc_of_lt hab]
  exact ⟨X ∘ nodeTime t₀ c, h.pullback, rfl, rfl, range_pullback X t₀ c a b,
    exponent_pullback F X t₀ c a b, integrable_pullback_iff F X t₀ a b hc, by simp [hc]⟩

/-- A positive solution with an integrable variational coefficient on its whole arc. -/
structure PositiveSolution (F : Scalar) (X : ℝ → ℝ) (a b : ℝ) : Prop where
  solves : SolvesOn F X (uIcc a b)
  positive : ∀ t ∈ uIcc a b, 0 < X t
  integrable : IntervalIntegrable (stateDeriv F X) volume a b

/-- A shot from value x at a to value y at b, with oriented exponent E.
The starting time may be greater than the ending time. -/
def Path (F : Scalar) (a b x y E : ℝ) : Prop :=
  ∃ X, PositiveSolution F X a b ∧ X a = x ∧ X b = y ∧ exponent F X a b = E

variable {d x y z E E₁ E₂ u v w : ℝ}

theorem PositiveSolution.path (h : PositiveSolution F X a b) :
    Path F a b (X a) (X b) (exponent F X a b) :=
  ⟨X, h, rfl, rfl, rfl⟩

theorem Path.endpoint_pos (h : Path F a b x y E) : 0 < x ∧ 0 < y := by
  obtain ⟨X, hX, rfl, rfl, _⟩ := h
  exact ⟨hX.positive _ left_mem_uIcc, hX.positive _ right_mem_uIcc⟩

/-- A zero-length arc keeps its state and has zero exponent. -/
theorem Path.self_iff : Path F a a x y E ↔ 0 < x ∧ y = x ∧ E = 0 := by
  constructor
  · rintro ⟨X, hX, rfl, rfl, rfl⟩
    exact ⟨hX.positive _ left_mem_uIcc, rfl, by simp [exponent]⟩
  · rintro ⟨hx, hy, rfl⟩
    subst y
    refine ⟨fun _ => x, ⟨?_, fun _ _ => hx, IntervalIntegrable.refl⟩, rfl, rfl,
      by simp [exponent]⟩
    intro t ht
    simp only [uIcc_self, mem_singleton_iff] at ht
    subst t
    rw [hasDerivWithinAt_iff_tendsto_slope]
    simp

theorem PositiveSolution.pullback (hc : c ≠ 0)
    (h : PositiveSolution F X (nodeTime t₀ c a) (nodeTime t₀ c b)) :
    PositiveSolution (scaled F t₀ c) (X ∘ nodeTime t₀ c) a b :=
  ⟨h.solves.pullback, fun _ hs => h.positive _ (nodeTime_mapsTo _ _ _ _ hs),
    (integrable_pullback_iff F X t₀ a b hc).mpr h.integrable⟩

theorem PositiveSolution.pushforward (hc : c ≠ 0)
    (h : PositiveSolution (scaled F t₀ c) Y a b) :
    PositiveSolution F (Y ∘ localTime t₀ c) (nodeTime t₀ c a) (nodeTime t₀ c b) :=
  ⟨h.solves.pushforward hc, fun _ ht => h.positive _ (localTime_mapsTo hc ht),
    (integrable_pushforward_iff F Y t₀ a b hc).mpr h.integrable⟩

/-- The two time coordinates describe the same endpoint and exponent relation. -/
theorem path_scaled_iff (hc : c ≠ 0) :
    Path (scaled F t₀ c) a b x y E ↔
      Path F (nodeTime t₀ c a) (nodeTime t₀ c b) x y E := by
  constructor
  · rintro ⟨Y, hY, rfl, rfl, rfl⟩
    exact ⟨_, hY.pushforward hc, by simp [hc], by simp [hc],
      exponent_pushforward F Y t₀ a b hc⟩
  · rintro ⟨X, hX, rfl, rfl, rfl⟩
    exact ⟨_, hX.pullback hc, rfl, rfl, exponent_pullback F X t₀ c a b⟩

/-- Restriction may change orientation or collapse the arc to a point. -/
theorem PositiveSolution.subarc (h : PositiveSolution F X a b)
    (hu : u ∈ uIcc a b) (hv : v ∈ uIcc a b) : PositiveSolution F X u v := by
  have hsub := uIcc_subset_uIcc hu hv
  exact ⟨fun t ht => (h.solves t (hsub ht)).mono hsub,
    fun t ht => h.positive t (hsub ht), h.integrable.mono_set hsub⟩

theorem PositiveSolution.reverse (h : PositiveSolution F X a b) : PositiveSolution F X b a :=
  h.subarc right_mem_uIcc left_mem_uIcc

/-- Any part of a positive local solution yields a physical shot, with its local exponent. -/
theorem path_of_scaled_subarc (hab : a < b) (hc : c ≠ 0)
    (h : SolvesOn (scaled F t₀ c) Y (Icc a b)) (hp : ∀ s ∈ Icc a b, 0 < Y s)
    (hi : IntervalIntegrable (stateDeriv (scaled F t₀ c) Y) volume a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    Path F (nodeTime t₀ c u) (nodeTime t₀ c v) (Y u) (Y v) (exponent (scaled F t₀ c) Y u v) := by
  rw [← uIcc_of_lt hab] at h hp hu hv
  have hY : PositiveSolution (scaled F t₀ c) Y a b := ⟨h, hp, hi⟩
  exact (path_scaled_iff hc).mp (hY.subarc hu hv).path

theorem exponent_reverse (F : Scalar) (X : ℝ → ℝ) (a b : ℝ) :
    exponent F X b a = -exponent F X a b :=
  intervalIntegral.integral_symm a b

/-- The two integrability hypotheses allow cancellation even when the arcs overlap. -/
theorem exponent_add (hab : IntervalIntegrable (stateDeriv F X) volume a b)
    (hbd : IntervalIntegrable (stateDeriv F X) volume b d) :
    exponent F X a b + exponent F X b d = exponent F X a d :=
  intervalIntegral.integral_add_adjacent_intervals hab hbd

/-- Oriented additivity for three points in any order on a single solution. -/
theorem PositiveSolution.exponent_add (h : PositiveSolution F X a b)
    (hu : u ∈ uIcc a b) (hv : v ∈ uIcc a b) (hw : w ∈ uIcc a b) :
    exponent F X u v + exponent F X v w = exponent F X u w :=
  ArcScale.exponent_add (h.subarc hu hv).integrable (h.subarc hv hw).integrable

theorem Path.reverse (h : Path F a b x y E) : Path F b a y x (-E) := by
  obtain ⟨X, hX, rfl, rfl, rfl⟩ := h
  exact ⟨X, hX.reverse, rfl, rfl, exponent_reverse F X a b⟩

theorem Path.reverse_iff : Path F b a y x (-E) ↔ Path F a b x y E :=
  ⟨fun h => by simpa only [neg_neg] using h.reverse, Path.reverse⟩

/-- Three consecutive portions of the same graph. The two cuts may be in either order. -/
theorem Path.subarcs (h : Path F a b x y E) (hu : u ∈ uIcc a b) (hv : v ∈ uIcc a b) :
    ∃ p q A B C, Path F a u x p A ∧ Path F u v p q B ∧ Path F v b q y C ∧ E = A + B + C := by
  obtain ⟨X, hX, rfl, rfl, rfl⟩ := h
  refine ⟨_, _, _, _, _, (hX.subarc left_mem_uIcc hu).path, (hX.subarc hu hv).path,
    (hX.subarc hv right_mem_uIcc).path, ?_⟩
  rw [hX.exponent_add left_mem_uIcc hu hv, hX.exponent_add left_mem_uIcc hv right_mem_uIcc]

theorem stateDeriv_eqOn {I : Set ℝ} (F : Scalar) (h : EqOn X Y I) :
    EqOn (stateDeriv F X) (stateDeriv F Y) I :=
  fun t ht => congrArg (deriv (F t)) (h ht)

theorem exponent_congr (F : Scalar) (h : EqOn X Y (uIcc a b)) :
    exponent F X a b = exponent F Y a b :=
  intervalIntegral.integral_congr (stateDeriv_eqOn F h)

theorem PositiveSolution.congr (h : PositiveSolution F X a b) (he : EqOn X Y (uIcc a b)) :
    PositiveSolution F Y a b := by
  refine ⟨?_, ?_, h.integrable.congr ((stateDeriv_eqOn F he).mono uIoc_subset_uIcc)⟩
  · intro t ht
    rw [← he ht]
    exact (h.solves t ht).congr_of_mem (fun _ hu => (he hu).symm) ht
  · intro t ht
    rw [← he ht]
    exact h.positive t ht

/-- Outside a closed set its neighborhood filter is empty, so the within derivative
imposes no further condition when taking a union of closed arcs. -/
private theorem SolvesOn.derivWithin_closed {I : Set ℝ} (h : SolvesOn F X I)
    (hI : IsClosed I) (t : ℝ) : HasDerivWithinAt X (F t (X t)) I t := by
  by_cases ht : t ∈ I
  · exact h t ht
  have hout : t ∉ closure I := by rwa [hI.closure_eq]
  rw [hasDerivWithinAt_iff_tendsto_slope' ht, notMem_closure_iff_nhdsWithin_eq_bot.mp hout]
  exact tendsto_bot

/-- At a common endpoint the two within derivatives both equal the field value. -/
theorem PositiveSolution.join (h₁ : PositiveSolution F X a b)
    (h₂ : PositiveSolution F X b d) : PositiveSolution F X a d := by
  refine ⟨?_, ?_, h₁.integrable.trans h₂.integrable⟩
  · intro t _
    exact ((h₁.solves.derivWithin_closed isClosed_uIcc t).union
      (h₂.solves.derivWithin_closed isClosed_uIcc t)).mono uIcc_subset_uIcc_union_uIcc
  · intro t ht
    rcases uIcc_subset_uIcc_union_uIcc (b := b) ht with h | h
    · exact h₁.positive t h
    · exact h₂.positive t h

/-- Glue compatible graphs. For any two subarcs ending and starting at the join,
the resulting exponent is the sum of their exponents, even with backtracking. -/
theorem PositiveSolution.glue_of_eqOn (hX : PositiveSolution F X a b)
    (hY : PositiveSolution F Y b d) (he : EqOn X Y (uIcc a b ∩ uIcc b d)) :
    ∃ Z, PositiveSolution F Z a d ∧ EqOn Z X (uIcc a b) ∧ EqOn Z Y (uIcc b d) ∧
      ∀ u ∈ uIcc a b, ∀ v ∈ uIcc b d,
        exponent F Z u v = exponent F X u b + exponent F Y b v := by
  classical
  let Z := (uIcc a b).piecewise X Y
  have hZX : EqOn Z X (uIcc a b) := fun _ ht => piecewise_eq_of_mem _ _ _ ht
  have hZY : EqOn Z Y (uIcc b d) := by
    intro t ht
    by_cases hs : t ∈ uIcc a b
    · exact (hZX hs).trans (he ⟨hs, ht⟩)
    · exact piecewise_eq_of_notMem _ _ _ hs
  have h₁ := hX.congr hZX.symm
  have h₂ := hY.congr hZY.symm
  refine ⟨Z, h₁.join h₂, hZX, hZY, ?_⟩
  intro u hu v hv
  rw [← ArcScale.exponent_add (h₁.subarc hu right_mem_uIcc).integrable
      (h₂.subarc left_mem_uIcc hv).integrable,
    exponent_congr F (hZX.mono (uIcc_subset_uIcc_right hu)),
    exponent_congr F (hZY.mono (uIcc_subset_uIcc_left hv))]

/-- Consecutive arcs in either direction need only agree at their common endpoint. -/
theorem PositiveSolution.glue (hX : PositiveSolution F X a b)
    (hY : PositiveSolution F Y b d) (hb : b ∈ uIcc a d) (he : X b = Y b) :
    ∃ Z, PositiveSolution F Z a d ∧ EqOn Z X (uIcc a b) ∧ EqOn Z Y (uIcc b d) ∧
      ∀ u ∈ uIcc a b, ∀ v ∈ uIcc b d,
        exponent F Z u v = exponent F X u b + exponent F Y b v := by
  apply hX.glue_of_eqOn hY
  intro t ht
  have : t = b := by
    simp only [mem_inter_iff, mem_uIcc] at ht hb
    grind
  rwa [this]

theorem Path.glue (h₁ : Path F a b x y E₁) (h₂ : Path F b d y z E₂)
    (hb : b ∈ uIcc a d) : Path F a d x z (E₁ + E₂) := by
  obtain ⟨X, hX, rfl, hXb, rfl⟩ := h₁
  obtain ⟨Y, hY, hYb, rfl, rfl⟩ := h₂
  obtain ⟨Z, hZ, hZX, hZY, hadd⟩ := hX.glue hY hb (hXb.trans hYb.symm)
  exact ⟨Z, hZ, hZX left_mem_uIcc, hZY right_mem_uIcc, hadd a left_mem_uIcc d right_mem_uIcc⟩

/-- Splitting a shot at any intermediate time is equivalent to composing two shots. -/
theorem Path.split_iff (hb : b ∈ uIcc a d) :
    Path F a d x z E ↔ ∃ y A B, Path F a b x y A ∧ Path F b d y z B ∧ E = A + B := by
  constructor
  · rintro ⟨X, hX, rfl, rfl, rfl⟩
    exact ⟨_, _, _, (hX.subarc left_mem_uIcc hb).path, (hX.subarc hb right_mem_uIcc).path,
      (hX.exponent_add left_mem_uIcc hb right_mem_uIcc).symm⟩
  · rintro ⟨y, A, B, h₁, h₂, rfl⟩
    exact h₁.glue h₂ hb

end Periodic.ArcScale
