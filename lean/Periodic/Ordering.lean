-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

/-- At a positive meeting time, local uniqueness backwards gives an earlier meeting.
Only analyticity at the common point is needed. -/
private theorem earlier_meeting {g : Scalar} {u v : ℝ → ℝ} {T t : ℝ}
    (hu : Solves g 0 T u) (hv : Solves g 0 T v) (ht : t ∈ Icc 0 T) (ht₀ : 0 < t)
    (ha : AnalyticAt ℝ (Function.uncurry g) (t, u t)) (heq : u t = v t) :
    ∃ a ∈ Ico 0 t, u a = v a := by
  obtain ⟨K, U, hU, hLip⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  -- The same Lipschitz constant works on every time slice of this neighborhood.
  let S (s : ℝ) := {y : ℝ | (s, y) ∈ U}
  have hslice (s : ℝ) : LipschitzOnWith K (g s) (S s) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa only [dist_prod_same_left, Function.uncurry_apply_pair] using
      hLip.dist_le_mul (s, x) hx (s, y) hy
  -- Both graphs stay in the neighborhood on a common interval ending at t.
  have huU : {s | u s ∈ S s} ∈ 𝓝 t :=
    (continuousAt_id.prodMk (hu t ht).continuousAt).preimage_mem_nhds hU
  have hvU : {s | v s ∈ S s} ∈ 𝓝 t :=
    (continuousAt_id.prodMk (hv t ht).continuousAt).preimage_mem_nhds (heq ▸ hU)
  obtain ⟨a, ha₀, hstay⟩ := exists_Ioc_subset_of_mem_nhds' (inter_mem huU hvU) ht₀
  have hsub : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha₀.1 ht.2
  have hagree : EqOn u v (Icc a t) :=
    ODE_solution_unique_of_mem_Icc_left (fun s _ => hslice s)
      (fun s hs => (hu s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (hsub (Ioc_subset_Icc_self hs))).hasDerivWithinAt)
      (fun _ hs => (hstay hs).1)
      (fun s hs => (hv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hv s (hsub (Ioc_subset_Icc_self hs))).hasDerivWithinAt)
      (fun _ hs => (hstay hs).2) heq
  exact ⟨a, ha₀, hagree (left_mem_Icc.mpr ha₀.2.le)⟩

/-- Strict initial order persists along scalar solutions when the field is analytic
at every point of the lower graph. -/
theorem order_paths {g : Scalar} {u v : ℝ → ℝ} {T : ℝ}
    (hu : Solves g 0 T u) (hv : Solves g 0 T v)
    (ha : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Function.uncurry g) (t, u t))
    (h : u 0 < v 0) : ∀ t ∈ Icc 0 T, u t < v t := by
  have hcu : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  intro t ht
  by_contra! hrev
  -- A reversal forces a meeting, and compactness gives a first one.
  have hzero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (ht.1.trans ht.2)
  obtain ⟨s, hs, heq⟩ := isPreconnected_Icc.intermediate_value₂ hzero ht hcu hcv h.le hrev
  have hcompact : IsCompact {r ∈ Icc 0 T | u r = v r} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hcu hcv) (fun _ hr => hr.1)
  obtain ⟨r, ⟨hr, hmeet⟩, hfirst⟩ := hcompact.exists_isLeast ⟨s, hs, heq⟩
  have hr₀ : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact h.ne hmeet)
  obtain ⟨a, ha', hagree⟩ := earlier_meeting hu hv hr hr₀ (ha r hr) hmeet
  exact ha'.2.not_ge (hfirst ⟨⟨ha'.1, ha'.2.le.trans hr.2⟩, hagree⟩)

/-- A finite family of distinct initial values can be indexed in strictly increasing order. -/
theorem sort_fin {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin N), StrictMono (x ∘ σ) :=
  ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp (Tuple.sort x).injective)⟩

/-- Distinct limits keep a finite family of perturbed values distinct near zero. -/
lemma eventually_inj {N : ℕ} {x : Fin N → ℝ} {b : Fin N → ℝ → ℝ}
    (hx : Function.Injective x) (hb : ∀ i, Tendsto (b i) (𝓝 0) (𝓝 (x i))) :
    ∀ᶠ p in 𝓝 (0 : ℝ), Function.Injective (fun i => b i p) := by
  change ∀ᶠ p in 𝓝 (0 : ℝ), ∀ i j, b i p = b j p → i = j
  simp only [eventually_all, eventually_imp_distrib_right]
  exact fun i j hij => hx (tendsto_nhds_unique_of_frequently_eq (hb i) (hb j) hij)

end Periodic
