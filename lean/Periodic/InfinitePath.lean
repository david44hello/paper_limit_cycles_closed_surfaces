-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Stability
public import Periodic.IntervalFlow
@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Periodic.Shooting

variable {f : Family} {g : Scalar} {l r : ℝ → ℝ}

private theorem stateJet_value (G : Scalar) : stateJet G 0 = G := by
  funext s z
  exact congrFun (iteratedDeriv_zero (f := G s)) z

private theorem stateJet_first (G : Scalar) : stateJet G 1 = Stability.dx G := by
  funext s z
  exact congrFun (iteratedDeriv_one (f := G s)) z

private theorem stateJet_second (G : Scalar) : stateJet G 2 = Stability.dxx G := by
  funext s z
  change iteratedDeriv (1 + 1) (G s) z = deriv (deriv (G s)) z
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem smooth_of_regular (hg : Regular g) (t z : ℝ) (hz : 0 < z) :
    Stability.Smooth g t z := by
  have hn : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t,z) := prod_mem_nhds univ_mem (Ioi_mem_nhds hz)
  refine ⟨?_, ?_, (hg.1 t).contDiffAt (Ioi_mem_nhds hz)⟩
  · simpa only [stateJet_value] using (hg.2 0).continuousAt hn
  · simpa only [stateJet_first] using (hg.2 1).continuousAt hn

private theorem continuous_jet_on_path (hg : Regular g) {u : ℝ → ℝ}
    (hc : Continuous u) (hp : ∀ t, 0 < u t) (j : Fin 3) :
    Continuous (fun t => stateJet g j t (u t)) :=
  (hg.2 j).comp_continuous (continuous_id.prodMk hc) (fun t => ⟨mem_univ _, hp t⟩)

/-- A common positive interval contains both tails. Extrema on the intervening
compact interval then give bounds for the entire path. -/
private theorem positive_path_range {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {u : ℝ → ℝ}
    (h₀ : Tendsto u atBot (𝓝 x)) (h₁ : Tendsto u atTop (𝓝 y))
    (hc : Continuous u) (hp : ∀ t, 0 < u t) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t, u t ∈ Icc a b := by
  let c := min x y / 2
  let d := max x y + 1
  have hmin : c < min x y := half_lt_self (lt_min hx hy)
  have hmax : max x y < d := lt_add_one _
  have hleft : ∀ᶠ t in atBot, u t ∈ Ioo c d :=
    h₀ (Ioo_mem_nhds (hmin.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hmax))
  have hright : ∀ᶠ t in atTop, u t ∈ Ioo c d :=
    h₁ (Ioo_mem_nhds (hmin.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hmax))
  obtain ⟨A, hA⟩ := eventually_atBot.mp hleft
  obtain ⟨B, hB⟩ := eventually_atTop.mp hright
  have ne : (Icc A (max A B)).Nonempty := ⟨A, le_rfl, le_max_left _ _⟩
  obtain ⟨p, _, hlow⟩ := isCompact_Icc.exists_isMinOn ne hc.continuousOn
  obtain ⟨q, _, hhigh⟩ := isCompact_Icc.exists_isMaxOn ne hc.continuousOn
  refine ⟨min c (u p), max d (u q), lt_min (half_pos (lt_min hx hy)) (hp p), ?_⟩
  have tails : Ioo c d ⊆ Icc (min c (u p)) (max d (u q)) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  intro t
  rcases le_total t A with ht | ht
  · exact tails (hA t ht)
  rcases le_total B t with ht' | ht'
  · exact tails (hB t ht')
  have htI : t ∈ Icc A (max A B) := ⟨ht, ht'.trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (hlow htI), (hhigh htI).trans (le_max_right _ _)⟩

private theorem integrable_weight (C : ℝ) : Integrable (fun s : ℝ => C / (1 + s^2)) := by
  simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C

/-- Extend the integrand by zero off the moving interval. Each fixed time
eventually lies in its interior, so the extension preserves the pointwise limit. -/
private theorem moving_integral_zero (hl : Tendsto l atTop atBot) (hr : Tendsto r atTop atTop)
    {E : ℝ → ℝ → ℝ} (hc : ∀ᶠ N in atTop, Continuous (E N))
    {B : ℝ → ℝ} (hn : ∀ t, 0 ≤ B t) (hi : Integrable B)
    (hb : ∀ᶠ N in atTop, ∀ t ∈ Icc (l N) (r N), ‖E N t‖ ≤ B t)
    (he : ∀ t, Tendsto (fun N => E N t) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ t in l N..r N, E N t) atTop (𝓝 0) := by
  let J (N : ℝ) := (Ioc (l N) (r N)).indicator (E N)
  have hlim : Tendsto (fun N => ∫ t : ℝ, J N t) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards [hc] with N hN
      exact (hN.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [hb] with N hN
      refine ae_of_all _ fun t => ?_
      by_cases ht : t ∈ Ioc (l N) (r N)
      · rw [show J N t = E N t from indicator_of_mem ht _]
        exact hN t (Ioc_subset_Icc_self ht)
      · simpa only [J, indicator_of_notMem ht, norm_zero] using hn t
    · exact hi
    · refine ae_of_all _ fun t => (he t).congr' ?_
      filter_upwards [hl.eventually_lt_atBot t, hr.eventually_ge_atTop t] with N h₁ h₂
      exact (indicator_of_mem (show t ∈ Ioc (l N) (r N) from ⟨h₁, h₂⟩) (E N)).symm
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hl.eventually_le_atBot 0, hr.eventually_ge_atTop 0] with N h₁ h₂
  exact (integral_indicator measurableSet_Ioc).trans
    (intervalIntegral.integral_of_le (h₁.trans h₂)).symm

/-- Along a positive solution with positive finite limits at both ends, a fixed
tube works on all sufficiently large shooting intervals. The field and its
first state derivative converge in integral along the path, and the limiting
logarithmic derivative is the integral over the whole line. -/
theorem infinite_tube (hl : Tendsto l atTop atBot) (hr : Tendsto r atTop atTop)
    (hf : ∀ᶠ N in atTop, Regular (f N)) (hg : Regular g)
    (hb : BoundedJets f l r) (hd : LimitBounds g)
    (h : ∀ s, ∀ z > 0, ∀ j, Tendsto (fun N => stateJet (f N) j s z) atTop
      (𝓝 (stateJet g j s z))) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {u : ℝ → ℝ}
    (h₀ : Tendsto u atBot (𝓝 x)) (h₁ : Tendsto u atTop (𝓝 y))
    (hu : ∀ t, 0 < u t ∧ HasDerivAt u (g t (u t)) t) :
    ∃ R M : ℝ, ∃ K : ℝ → ℝ, 0 < R ∧ (∀ t, R < u t) ∧
      (∀ᶠ N in atTop, Stability.Tube (f N) (l N) (r N) u K R M ∧
        Stability.Ready g (l N) (r N) u) ∧
      Tendsto (fun N => Stability.errorSize (f N) g (l N) (r N) u) atTop (𝓝 0) ∧
      Tendsto (fun N => Stability.errorSize (Stability.dx (f N)) (Stability.dx g)
        (l N) (r N) u) atTop (𝓝 0) ∧
      ∃ D : ℝ, Tendsto (fun N => Stability.logDerivative g (l N) (r N) u) atTop (𝓝 D) := by
  have hp : ∀ t, 0 < u t := fun t => (hu t).1
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).2.continuousAt
  obtain ⟨a, b, ha, hrange⟩ := positive_path_range hx hy h₀ h₁ hc hp
  -- Half the lower bound leaves room for a closed tube on both sides of the graph.
  let R := a / 2
  have hR : 0 < R := half_pos ha
  have hgap (t : ℝ) : R < u t := (half_lt_self ha).trans_le (hrange t).1
  have htube (t z : ℝ) (hz : |z - u t| ≤ R) : z ∈ Icc R (b + R) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hz
    obtain ⟨ht₁, ht₂⟩ := hrange t
    constructor
    · dsimp [R] at hlo ⊢
      linarith
    · linarith
  have hpath (t : ℝ) : u t ∈ Icc R (b + R) := htube t (u t) (by simpa using hR.le)
  have hab : R ≤ b + R := (hpath 0).1.trans (hpath 0).2
  obtain ⟨C, hC, hbound⟩ := hb R (b + R) hR hab
  obtain ⟨B, hB, hlimit⟩ := hd R (b + R) hR hab
  let K (t : ℝ) := C / (1 + t^2)
  have hK (t : ℝ) : 0 ≤ K t := by unfold K; positivity
  have hKc : Continuous K := by
    unfold K
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (by intro t; positivity)
  have hKi : Integrable K := integrable_weight C
  -- The same integrable majorant controls the error for each order of state derivative.
  have herror (j : Fin 3) :
      Tendsto (fun N => Stability.errorSize (stateJet (f N) j) (stateJet g j)
        (l N) (r N) u) atTop (𝓝 0) := by
    let E (N t : ℝ) := |stateJet (f N) j t (u t) - stateJet g j t (u t)|
    refine moving_integral_zero hl hr (E := E) ?_ (fun t => ?_) (integrable_weight (C + B)) ?_ ?_
    · filter_upwards [hf] with N hN
      exact ((continuous_jet_on_path hN hc hp j).sub (continuous_jet_on_path hg hc hp j)).abs
    · positivity
    · filter_upwards [hbound] with N hN t ht
      unfold E
      rw [Real.norm_eq_abs, abs_abs, add_div]
      exact (abs_sub ..).trans (add_le_add (hN t ht _ (hpath t) j) (hlimit t _ (hpath t) j))
    · intro t
      simpa only [E, sub_self, abs_zero] using
        ((h t (u t) (hp t) j).sub_const (stateJet g j t (u t))).abs
  refine ⟨R, ∫ t : ℝ, K t, K, hR, hgap, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf, hbound, hl.eventually_lt_atBot 0, hr.eventually_ge_atTop 0]
      with N hreg hN hlN hrN
    have hlr := hlN.trans_le hrN
    refine ⟨⟨hlr, hR, hc.continuousOn, hKc.continuousOn, fun t _ => hK t, ?_, ?_⟩,
      fun t _ => (hu t).2, ?_⟩
    · rw [intervalIntegral.integral_of_le hlr.le]
      exact setIntegral_le_integral hKi (ae_of_all _ hK)
    · intro t ht z hz
      have hzI := htube t z hz
      refine ⟨smooth_of_regular hreg t z (hR.trans_le hzI.1), ?_, ?_⟩
      · simpa only [stateJet_first] using hN t ht z hzI 1
      · simpa only [stateJet_second] using hN t ht z hzI 2
    · intro t _
      have hn : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t, u t) := prod_mem_nhds univ_mem (Ioi_mem_nhds (hp t))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with p hpos
      exact smooth_of_regular hg p.1 p.2 hpos.2
  · simpa only [stateJet_value] using herror 0
  · simpa only [stateJet_first] using herror 1
  · have hi : Integrable (fun t => stateJet g 1 t (u t)) := by
      refine (integrable_weight B).mono' (continuous_jet_on_path hg hc hp 1).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs]
      exact hlimit t _ (hpath t) 1
    refine ⟨∫ t : ℝ, Stability.dx g t (u t), ?_⟩
    simpa only [Stability.logDerivative, stateJet_first] using
      intervalIntegral_tendsto_integral hi hl hr

end Periodic.Shooting
