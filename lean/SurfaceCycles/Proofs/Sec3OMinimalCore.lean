-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SurfaceCycles.Defs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Section 3 core theorems: vanishing orders, logarithmic derivative test, single-crossing, and o-minimal calculus

This module proves, completely from Lean's three standard axioms:
1. `corollary_sec3_one_sided_order_one_proof`: an orientation-reversing real analytic first
   return has displacement vanishing order `1`.
2. `tendsto_logDeriv_mul_eq_analyticOrderNatAt`: for any real analytic function `D` at `z`
   with `D z = 0` and finite order `k = analyticOrderNatAt D z ≥ 1`,
   `h * deriv D (z + h) / D (z + h) → k` as `h → 0⁺`.
3. `ominimal_definable_nat_subset_finite`: in any `OMinimalStructure M`, any `M`-definable
   subset of `ℝ` contained in `ℕ` is finite.
4. `separating_orbit_single_crossing`: a separating periodic orbit with consistent crossing
   side meets any connected oriented transverse arc at most once.
5. `analyticOrderAt_ne_top_of_isolated`: for any isolated periodic orbit with a regular
   analytic transverse first-return map `r`, the displacement `r - id` cannot vanish to
   infinite order (`analyticOrderAt (fun s => r s - s) 0 ≠ ⊤`).
6. First-order definable-set calculus for any `OMinimalStructure M`, including definability
   of isolated points and definability of the right-hand logarithmic-derivative limit set.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Classical

namespace SurfaceCycles

/-! ## 1. One-sided orientation-reversing return order = 1 -/

/-- For an orientation-reversing real analytic return germ `r` (`r 0 = 0`, `deriv r 0 < 0`),
the displacement `s ↦ r s - s` has vanishing order exactly `1`. -/
theorem corollary_sec3_one_sided_order_one_proof
    (r : ℝ → ℝ) (hr : AnalyticAt ℝ r 0) (hr0 : r 0 = 0) (hrev : deriv r 0 < 0) :
    analyticOrderAt (fun s => r s - s) 0 = 1 := by
  have hsub : AnalyticAt ℝ (fun s => r s - s) 0 := hr.sub analyticAt_id
  have hzero : (fun s => r s - s) 0 = 0 := by simp [hr0]
  have hderiv : deriv (fun s => r s - s) 0 = deriv r 0 - 1 := by
    have hd1 : HasDerivAt r (deriv r 0) 0 := hr.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    exact (hd1.sub hd2).deriv
  have hne : deriv (fun s => r s - s) 0 ≠ 0 := by rw [hderiv]; linarith
  exact hsub.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hne

/-! ## 2. Logarithmic derivative vanishing order theorem (§3.4 trick) -/

/-- For any real analytic function `D : ℝ → ℝ` at `z` with `D z = 0` and finite vanishing
order `k = analyticOrderNatAt D z`, the right-hand limit of `h * D'(z + h) / D(z + h)`
as `h → 0⁺` equals `k`. -/
theorem tendsto_logDeriv_mul_eq_analyticOrderNatAt
    {D : ℝ → ℝ} {z : ℝ} (hD : AnalyticAt ℝ D z) (hDz : D z = 0)
    (hfin : analyticOrderAt D z ≠ ⊤) :
    Tendsto (fun h : ℝ => h * deriv D (z + h) / D (z + h))
      (𝓝[>] (0 : ℝ)) (𝓝 (analyticOrderNatAt D z : ℝ)) := by
  set k : ℕ := analyticOrderNatAt D z
  have hord : analyticOrderAt D z = (k : ℕ∞) := (ENat.natCast_toNat hfin).symm
  have hk_ne : k ≠ 0 := by
    intro hk0
    have h0 : analyticOrderAt D z = 0 := by rw [hord, hk0]; rfl
    rcases analyticOrderAt_eq_zero.mp h0 with hnot | hne
    · exact hnot hD
    · exact hne hDz
  obtain ⟨g, hg_an, hgz, hfac⟩ := (hD.analyticOrderAt_eq_natCast.mp hord)
  -- `hfac : ∀ᶠ w in 𝓝 z, D w = (w - z) ^ k • g w`
  have hcont_add0 : Tendsto (fun h : ℝ => z + h) (𝓝 (0 : ℝ)) (𝓝 z) := by
    have h := (continuous_const_add z).continuousAt (x := (0 : ℝ)).tendsto
    simpa [add_zero] using h
  have hD_shift : ∀ᶠ h in 𝓝 (0 : ℝ), D (z + h) = h ^ k * g (z + h) := by
    filter_upwards [hcont_add0.eventually hfac] with h hh
    simpa [add_sub_cancel_left] using hh
  -- Also near `0`, `g` is analytic at `z + h` and nonzero, and `D` agrees with `(w - z)^k * g w`
  -- on a neighborhood of `z + h`, so `deriv D (z + h)` equals the product rule!
  have hopen_fac : ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧
      (∀ w ∈ U, D w = (w - z) ^ k * g w) ∧
      (∀ w ∈ U, AnalyticAt ℝ g w) ∧
      (∀ w ∈ U, g w ≠ 0) := by
    have h1 : ∀ᶠ w in 𝓝 z, D w = (w - z) ^ k * g w := by
      filter_upwards [hfac] with w hw; simpa using hw
    have h2 : ∀ᶠ w in 𝓝 z, AnalyticAt ℝ g w := hg_an.eventually_analyticAt
    have h3 : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg_an.continuousAt.eventually_ne hgz
    have hall : {w | D w = (w - z) ^ k * g w ∧ AnalyticAt ℝ g w ∧ g w ≠ 0} ∈ 𝓝 z :=
      Filter.inter_mem h1 (Filter.inter_mem h2 h3)
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hall
    exact ⟨U, hUopen, hzU, fun w hw => (hUsub hw).1, fun w hw => (hUsub hw).2.1, fun w hw => (hUsub hw).2.2⟩
  obtain ⟨U, hUopen, hzU, hUD, hUg_an, hUg_ne⟩ := hopen_fac
  have hev_eq : (fun h : ℝ => h * deriv D (z + h) / D (z + h)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun h : ℝ => (k : ℝ) + h * deriv g (z + h) / g (z + h) := by
    have hmem : {h : ℝ | z + h ∈ U} ∈ 𝓝 (0 : ℝ) :=
      (hUopen.preimage (continuous_const_add z)).mem_nhds (by simpa using hzU)
    have hpos : {h : ℝ | 0 < h} ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds hmem) hpos] with h ⟨hhU, hhpos⟩
    have hD_nhds : D =ᶠ[𝓝 (z + h)] fun w => (w - z) ^ k * g w := by
      filter_upwards [hUopen.mem_nhds hhU] with w hw
      exact hUD w hw
    have hderiv_pow : HasDerivAt (fun w : ℝ => (w - z) ^ k) ((k : ℝ) * (z + h - z) ^ (k - 1) * 1) (z + h) :=
      ((hasDerivAt_id (z + h)).sub_const z).pow k
    have hderiv_g : HasDerivAt g (deriv g (z + h)) (z + h) := (hUg_an _ hhU).differentiableAt.hasDerivAt
    have hderiv_prod : HasDerivAt (fun w : ℝ => (w - z) ^ k * g w)
        ((k : ℝ) * h ^ (k - 1) * g (z + h) + h ^ k * deriv g (z + h)) (z + h) := by
      have hp := HasDerivAt.mul hderiv_pow hderiv_g
      rw [add_sub_cancel_left, mul_one] at hp
      exact hp
    have hderiv_D : deriv D (z + h) = (k : ℝ) * h ^ (k - 1) * g (z + h) + h ^ k * deriv g (z + h) :=
      (hderiv_prod.congr_of_eventuallyEq hD_nhds).deriv
    have hD_val : D (z + h) = h ^ k * g (z + h) := by
      simpa [add_sub_cancel_left] using hUD (z + h) hhU
    have hh_ne : h ≠ 0 := ne_of_gt hhpos
    have hhk_ne : h ^ k ≠ 0 := pow_ne_zero k hh_ne
    have hgzh_ne : g (z + h) ≠ 0 := hUg_ne _ hhU
    rw [hderiv_D, hD_val]
    have hpow_step : h * h ^ (k - 1) = h ^ k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [hm]; simp [pow_succ']
    field_simp [hhk_ne, hgzh_ne]
    calc h * ((k : ℝ) * h ^ (k - 1) * g (z + h) + h ^ k * deriv g (z + h))
        = (k : ℝ) * (h * h ^ (k - 1)) * g (z + h) + h ^ k * (h * deriv g (z + h)) := by ring
      _ = (k : ℝ) * h ^ k * g (z + h) + h ^ k * (h * deriv g (z + h)) := by rw [hpow_step]
      _ = h ^ k * ((k : ℝ) * g (z + h) + h * deriv g (z + h)) := by ring
  refine Tendsto.congr' hev_eq.symm ?_
  have hcont_add : Tendsto (fun h : ℝ => z + h) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    hcont_add0.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto (fun h : ℝ => g (z + h)) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) :=
    hg_an.continuousAt.tendsto.comp hcont_add
  have hdg_lim : Tendsto (fun h : ℝ => deriv g (z + h)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g z)) :=
    hg_an.deriv.continuousAt.tendsto.comp hcont_add
  have hzero_lim : Tendsto (fun h : ℝ => h * deriv g (z + h) / g (z + h)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum : Tendsto (fun h : ℝ => h * deriv g (z + h)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * deriv g z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul hdg_lim
    rw [zero_mul] at hnum
    have hdiv := hnum.div hg_lim hgz
    rwa [zero_div] at hdiv
  simpa using tendsto_const_nhds.add hzero_lim

/-! ## 3. 1D o-minimality finiteness of integer subsets -/

/-- In any o-minimal structure `M`, every `M`-definable subset of `ℝ` contained in `ℕ` is finite. -/
theorem ominimal_definable_nat_subset_finite (M : OMinimalStructure)
    {A : Set (Fin 1 → ℝ)} (hA : M.IsDefinable A)
    (hnat : ∀ t : ℝ, ![t] ∈ A → ∃ k : ℕ, t = (k : ℝ)) :
    {t : ℝ | ![t] ∈ A}.Finite := by
  obtain ⟨pts, I, hdecomp⟩ := M.ominimal_one hA
  -- Every open interval `{x | p.1 < x ∧ x < p.2}` in `I` must be empty, else it contains a
  -- non-integer real number!
  have hsub : {t : ℝ | ![t] ∈ A} ⊆ (pts : Set ℝ) := by
    intro t ht
    rw [hdecomp] at ht
    rcases ht with ht_pts | ht_int
    · exact ht_pts
    · exfalso
      simp only [mem_iUnion] at ht_int
      obtain ⟨p, hpI, hp1, hp2⟩ := ht_int
      -- Since `t` lies in the open interval `(p.1, p.2)`, pick `ε > 0` with `(t - ε, t + ε) ⊆ (p.1, p.2)`:
      have hopen : IsOpen {x : ℝ | p.1 < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < p.2} := by
        have h1 : IsOpen {x : ℝ | p.1 < (x : WithBot ℝ)} := by
          cases p.1 with
          | bot =>
            have : {x : ℝ | (⊥ : WithBot ℝ) < (x : WithBot ℝ)} = Set.univ := by
              ext x; simp [WithBot.bot_lt_coe]
            rw [this]; exact isOpen_univ
          | coe a =>
            have : {x : ℝ | (a : WithBot ℝ) < (x : WithBot ℝ)} = Ioi a := by
              ext x; simp [WithBot.coe_lt_coe]
            rw [this]; exact isOpen_Ioi
        have h2 : IsOpen {x : ℝ | (x : WithTop ℝ) < p.2} := by
          cases p.2 with
          | top =>
            have : {x : ℝ | (x : WithTop ℝ) < (⊤ : WithTop ℝ)} = Set.univ := by
              ext x; simp [WithTop.coe_lt_top]
            rw [this]; exact isOpen_univ
          | coe b =>
            have : {x : ℝ | (x : WithTop ℝ) < (b : WithTop ℝ)} = Iio b := by
              ext x; simp [WithTop.coe_lt_coe]
            rw [this]; exact isOpen_Iio
        exact h1.inter h2
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ⟨hp1, hp2⟩
      -- Pick `x = t + min (ε / 2) (1 / 2)`: since `t` is a natural number, `x` is strictly
      -- between `t` and `t + 1`, hence NOT a natural number!
      have ht_A : ![t] ∈ A := by
        change t ∈ {u : ℝ | ![u] ∈ A}
        rw [hdecomp]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hpI, hp1, hp2⟩)
      obtain ⟨k, rfl⟩ := hnat t ht_A
      set δ := min (ε / 2) (1 / 2 : ℝ)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hδ_lt_1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hx_in : (k : ℝ) + δ ∈ {x : ℝ | p.1 < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < p.2} := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact hδ_lt_ε
      have hx_A : ![(k : ℝ) + δ] ∈ A := by
        change (k : ℝ) + δ ∈ {u : ℝ | ![u] ∈ A}
        rw [hdecomp]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hpI, hx_in⟩)
      obtain ⟨m, hm⟩ := hnat ((k : ℝ) + δ) hx_A
      have hkm1 : k < m := by
        have : (k : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      have hkm2 : m < k + 1 := by
        have : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  exact pts.finite_toSet.subset hsub

/-! ## 4. Single-crossing lemma for separating periodic orbits (§3) -/

/-- A separating periodic orbit with consistent crossing side meets any connected oriented
transverse arc at most once. -/
theorem separating_orbit_single_crossing {S : RealAnalyticSurface}
    {X : AnalyticVectorField S} {O : Set S.carrier}
    (hside : HasConsistentCrossingSide X O)
    {a b : ℝ} {τ : ℝ → S.carrier} {i : S.idx}
    (hcont : ContinuousOn τ (Ioo a b))
    (hdom : ∀ s ∈ Ioo a b, τ s ∈ S.dom i)
    (hdiff : ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => S.toFun i (τ u)) (deriv (fun u => S.toFun i (τ u)) s) s)
    (htrans : ∀ s ∈ Ioo a b,
      0 < det2 (deriv (fun u => S.toFun i (τ u)) s) (X.localVec i (S.toFun i (τ s)))) :
    {s ∈ Ioo a b | τ s ∈ O}.Subsingleton := by
  rcases hside with ⟨Upos, Uneg, hUpos_open, hUneg_open, hdisj, hunion, hcross⟩
  have hO_closed : IsClosed O := by
    rw [← isOpen_compl_iff, ← hunion]
    exact hUpos_open.union hUneg_open
  intro s₁ hs₁ s₂ hs₂
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂ hs₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  -- At `s₁`, `τ` enters `Upos` on `(s₁, s₁ + ε₁)` (hence avoids `O` there!):
  obtain ⟨ε₁, hε₁_pos, _, hright₁⟩ :=
    hcross a b τ i hcont hdom hdiff htrans s₁ hs₁.1 hs₁.2
  -- Consider the nonempty set of crossings in `(s₁, s₂]`:
  let Hits : Set ℝ := {s ∈ Ioc s₁ s₂ | τ s ∈ O}
  have hHits_ne : Hits.Nonempty := ⟨s₂, ⟨hlt, le_rfl⟩, hs₂.2⟩
  have hHits_bdd : BddBelow Hits := ⟨s₁, fun s hs => le_of_lt hs.1.1⟩
  set sStar := sInf Hits
  have hsStar_ge : s₁ + min ε₁ (s₂ - s₁) ≤ sStar := by
    apply le_csInf hHits_ne
    intro s hs
    by_contra hsm
    push Not at hsm
    have hmem_right : s ∈ Ioo s₁ (s₁ + ε₁) :=
      ⟨hs.1.1, lt_of_lt_of_le hsm (by linarith [min_le_left ε₁ (s₂ - s₁)])⟩
    have hUpos_s : τ s ∈ Upos := hright₁ s hmem_right
    have hnotO : τ s ∈ Oᶜ := by rw [← hunion]; exact Or.inl hUpos_s
    exact hnotO hs.2
  have hsStar_gt : s₁ < sStar := by
    have : 0 < min ε₁ (s₂ - s₁) := lt_min hε₁_pos (sub_pos.mpr hlt)
    linarith
  have hsStar_le : sStar ≤ s₂ := csInf_le hHits_bdd ⟨⟨hlt, le_rfl⟩, hs₂.2⟩
  have hsStar_Ioo : sStar ∈ Ioo a b :=
    ⟨lt_trans hs₁.1.1 hsStar_gt, lt_of_le_of_lt hsStar_le hs₂.1.2⟩
  -- Since `Hits ⊆ Icc s₁ s₂` and `O` is closed and `τ` is continuous on `Icc s₁ s₂ ⊆ Ioo a b`,
  -- `sStar ∈ Hits`, so `τ sStar ∈ O`!
  have hsStar_O : τ sStar ∈ O := by
    have hIcc_sub : Icc s₁ s₂ ⊆ Ioo a b :=
      fun s hs => ⟨lt_of_lt_of_le hs₁.1.1 hs.1, lt_of_le_of_lt hs.2 hs₂.1.2⟩
    have hcl : IsClosed {s ∈ Icc s₁ s₂ | τ s ∈ O} :=
      (hcont.mono hIcc_sub).preimage_isClosed_of_isClosed isClosed_Icc hO_closed
    have hHits_sub : Hits ⊆ {s ∈ Icc s₁ s₂ | τ s ∈ O} :=
      fun s hs => ⟨⟨le_of_lt hs.1.1, hs.1.2⟩, hs.2⟩
    have hmem_cl : sStar ∈ closure Hits := csInf_mem_closure hHits_ne hHits_bdd
    have hmem_set : sStar ∈ {s ∈ Icc s₁ s₂ | τ s ∈ O} :=
      hcl.closure_subset_iff.mpr hHits_sub hmem_cl
    exact hmem_set.2
  -- By definition of `sStar = sInf Hits`, `(s₁, sStar)` contains NO crossing of `O`:
  have hno_hit : ∀ u ∈ Ioo s₁ sStar, τ u ∈ Upos ∪ Uneg := by
    intro u hu
    rw [hunion]
    intro huO
    have hu_hits : u ∈ Hits := ⟨⟨hu.1, le_trans (le_of_lt hu.2) hsStar_le⟩, huO⟩
    exact absurd (csInf_le hHits_bdd hu_hits) (not_le_of_gt hu.2)
  -- At `sStar`, `τ` approaches from `Uneg` on `(sStar - ε₂, sStar)`:
  obtain ⟨ε₂, hε₂_pos, hleft₂, _⟩ :=
    hcross a b τ i hcont hdom hdiff htrans sStar hsStar_Ioo hsStar_O
  -- Connectedness of `Ioo s₁ sStar` contradicts `τ '' Ioo s₁ sStar` meeting both `Upos` and `Uneg`:
  have hIoo_sub : Ioo s₁ sStar ⊆ Ioo a b :=
    fun u hu => ⟨lt_trans hs₁.1.1 hu.1, lt_of_lt_of_le hu.2 (le_trans hsStar_le (le_of_lt hs₂.1.2))⟩
  have hconn : IsPreconnected (τ '' Ioo s₁ sStar) :=
    isPreconnected_Ioo.image τ (hcont.mono hIoo_sub)
  have hsub_union : τ '' Ioo s₁ sStar ⊆ Upos ∪ Uneg := by
    rintro _ ⟨u, hu, rfl⟩; exact hno_hit u hu
  have hne_pos : (τ '' Ioo s₁ sStar ∩ Upos).Nonempty := by
    set u₁ := s₁ + min (ε₁ / 2) ((sStar - s₁) / 2)
    have hu₁_Ioo : u₁ ∈ Ioo s₁ sStar := by
      have hpos : 0 < min (ε₁ / 2) ((sStar - s₁) / 2) :=
        lt_min (half_pos hε₁_pos) (half_pos (sub_pos.mpr hsStar_gt))
      constructor
      · linarith
      · linarith [min_le_right (ε₁ / 2) ((sStar - s₁) / 2)]
    have hu₁_r : u₁ ∈ Ioo s₁ (s₁ + ε₁) :=
      ⟨hu₁_Ioo.1, by linarith [min_le_left (ε₁ / 2) ((sStar - s₁) / 2)]⟩
    exact ⟨τ u₁, ⟨u₁, hu₁_Ioo, rfl⟩, hright₁ u₁ hu₁_r⟩
  have hne_neg : (τ '' Ioo s₁ sStar ∩ Uneg).Nonempty := by
    set u₂ := sStar - min (ε₂ / 2) ((sStar - s₁) / 2)
    have hu₂_Ioo : u₂ ∈ Ioo s₁ sStar := by
      have hpos : 0 < min (ε₂ / 2) ((sStar - s₁) / 2) :=
        lt_min (half_pos hε₂_pos) (half_pos (sub_pos.mpr hsStar_gt))
      constructor
      · linarith [min_le_right (ε₂ / 2) ((sStar - s₁) / 2)]
      · linarith
    have hu₂_l : u₂ ∈ Ioo (sStar - ε₂) sStar :=
      ⟨by linarith [min_le_left (ε₂ / 2) ((sStar - s₁) / 2)], hu₂_Ioo.2⟩
    exact ⟨τ u₂, ⟨u₂, hu₂_Ioo, rfl⟩, hleft₂ u₂ hu₂_l⟩
  obtain ⟨y, _, hypos, hyneg⟩ := hconn Upos Uneg hUpos_open hUneg_open hsub_union hne_pos hne_neg
  exact Set.disjoint_left.mp hdisj hypos hyneg

/-! ## 5. Axiomatic `OMinimalStructure` definable-set calculus -/

namespace OMinimalStructure

lemma univ_mem (M : OMinimalStructure) (n : ℕ) : M.IsDefinable (Set.univ : Set (Fin n → ℝ)) := by
  rw [← compl_empty]; exact M.compl_mem (M.empty_mem n)

lemma inter_mem (M : OMinimalStructure) {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : M.IsDefinable A) (hB : M.IsDefinable B) : M.IsDefinable (A ∩ B) := by
  have h : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by rw [compl_union, compl_compl, compl_compl]
  rw [h]; exact M.compl_mem (M.union_mem (M.compl_mem hA) (M.compl_mem hB))

lemma sdiff_mem (M : OMinimalStructure) {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : M.IsDefinable A) (hB : M.IsDefinable B) : M.IsDefinable (A \ B) :=
  M.inter_mem hA (M.compl_mem hB)

lemma forall_mem (M : OMinimalStructure) {n : ℕ} {A : Set (Fin (n + 1) → ℝ)}
    (hA : M.IsDefinable A) : M.IsDefinable {x : Fin n → ℝ | ∀ t : ℝ, Fin.snoc x t ∈ A} := by
  have heq : {x : Fin n → ℝ | ∀ t : ℝ, Fin.snoc x t ∈ A} =
      ({x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ Aᶜ})ᶜ := by
    ext x; simp
  rw [heq]
  exact M.compl_mem (M.proj_mem (M.compl_mem hA))

lemma finset_biUnion_mem (M : OMinimalStructure) {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, M.IsDefinable (A i)) :
    M.IsDefinable (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.empty_mem n
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact M.union_mem (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

lemma finset_biInter_mem (M : OMinimalStructure) {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, M.IsDefinable (A i)) :
    M.IsDefinable (⋂ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.univ_mem n
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact M.inter_mem (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

/-- Equality of two coordinates `x i = x j` is definable. -/
lemma eq_coord_mem (M : OMinimalStructure) (n : ℕ) (i j : Fin n) :
    M.IsDefinable {x : Fin n → ℝ | x i = x j} := by
  have heq : {x : Fin n → ℝ | x i = x j} =
      {x : Fin n → ℝ | MvPolynomial.eval x (MvPolynomial.X i - MvPolynomial.X j) = 0} := by
    ext x; simp [sub_eq_zero]
  rw [heq]; exact M.poly_zero_mem n _

/-- Non-strict order `x i ≤ x j` is definable. -/
lemma le_coord_mem (M : OMinimalStructure) (n : ℕ) (i j : Fin n) :
    M.IsDefinable {x : Fin n → ℝ | x i ≤ x j} := by
  have heq : {x : Fin n → ℝ | x i ≤ x j} = {x : Fin n → ℝ | x j < x i}ᶜ := by
    ext x; simp
  rw [heq]; exact M.compl_mem (M.lt_mem n j i)

/-- Strict inequality `c < x i` with constant `c : ℝ` is definable. -/
lemma const_lt_coord_mem (M : OMinimalStructure) (n : ℕ) (c : ℝ) (i : Fin n) :
    M.IsDefinable {x : Fin n → ℝ | c < x i} := by
  have heq : {x : Fin n → ℝ | c < x i} =
      {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈
        ({z : Fin (n + 1) → ℝ | MvPolynomial.eval z (MvPolynomial.X (Fin.last n) - MvPolynomial.C c) = 0} ∩
         {z : Fin (n + 1) → ℝ | z (Fin.last n) < z (Fin.castSucc i)})} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Fin.snoc_last, Fin.snoc_castSucc, sub_eq_zero]
    constructor
    · intro h; exact ⟨c, rfl, h⟩
    · rintro ⟨t, rfl, h⟩; exact h
  rw [heq]
  exact M.proj_mem (M.inter_mem (M.poly_zero_mem (n + 1) _) (M.lt_mem (n + 1) (Fin.last n) (Fin.castSucc i)))

/-- Transport definability across an equality of dimensions `n₁ = n₂`. -/
lemma isDefinable_cast (M : OMinimalStructure) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {A : Set (Fin n₁ → ℝ)} (hA : M.IsDefinable A) :
    M.IsDefinable {z : Fin n₂ → ℝ | (fun i : Fin n₁ => z (Fin.cast h i)) ∈ A} := by
  subst h
  exact hA

/-- Left-cylinder iterated `k` times: lift `A ⊆ ℝ^m` to `ℝ^{k + m}` on the last `m` coordinates. -/
lemma cyl_left_iter (M : OMinimalStructure) (k : ℕ) {m : ℕ} {A : Set (Fin m → ℝ)}
    (hA : M.IsDefinable A) :
    M.IsDefinable {z : Fin (k + m) → ℝ | (fun i : Fin m => z (Fin.natAdd k i)) ∈ A} := by
  induction k with
  | zero =>
    have h := M.isDefinable_cast (Nat.zero_add m).symm hA
    convert h using 1
    ext z; simp only [Set.mem_ofPred_eq]
    have hf : (fun i : Fin m => z (Fin.natAdd 0 i)) = (fun i : Fin m => z (Fin.cast (Nat.zero_add m).symm i)) := by
      funext i; congr 1; exact Fin.ext (by simp)
    rw [hf]
  | succ k ih =>
    have h1 := M.cyl_left ih
    have h2 := M.isDefinable_cast (by omega : k + m + 1 = k + 1 + m) h1
    convert h2 using 1
    ext z; simp only [Set.mem_ofPred_eq]
    have hf : (fun i : Fin m => z (Fin.natAdd (k + 1) i)) =
        (fun i : Fin m => z (Fin.cast (by omega : k + m + 1 = k + 1 + m) (Fin.natAdd k i).succ)) := by
      funext i; congr 1; exact Fin.ext (by simp; omega)
    rw [hf]

/-- Project out the last `m` coordinates from a definable set in `ℝ^{n + m}`. -/
lemma proj_iter (M : OMinimalStructure) {n : ℕ} (m : ℕ) {B : Set (Fin (n + m) → ℝ)}
    (hB : M.IsDefinable B) :
    M.IsDefinable {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ B} := by
  induction m with
  | zero =>
    have heq : {x : Fin n → ℝ | ∃ y : Fin 0 → ℝ, Fin.append x y ∈ B} =
        {x : Fin n → ℝ | x ∈ B} := by
      ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy⟩
        have hxy : Fin.append x y = x := by
          ext i; simpa [Fin.castAdd] using Fin.append_left x y i
        rwa [← hxy]
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        have hxy : Fin.append x Fin.elim0 = x := by
          ext i; simp [Fin.castAdd]
        rwa [hxy]
    rw [heq]; exact hB
  | succ m ih =>
    have h1 : M.IsDefinable {w : Fin (n + m) → ℝ | ∃ t : ℝ, Fin.snoc w t ∈ B} :=
      M.proj_mem hB
    have h2 := ih h1
    convert h2 using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last m), ?_⟩
      have hvec : Fin.snoc (Fin.append x (Fin.init y)) (y (Fin.last m)) = Fin.append x y := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          have h1 : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext rfl
          rw [h1, Fin.append_right]
        · rw [Fin.snoc_castSucc]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have h1 : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
            rw [h1, Fin.append_left, Fin.append_left]
          · have h1 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := Fin.ext rfl
            rw [h1, Fin.append_right, Fin.append_right, Fin.init_def]
      rwa [hvec]
    · rintro ⟨y₀, t, hy⟩
      refine ⟨Fin.snoc y₀ t, ?_⟩
      have hvec : Fin.append x (Fin.snoc y₀ t) = Fin.snoc (Fin.append x y₀) t := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          have h1 : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext rfl
          rw [h1, Fin.append_right, Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have h1 : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := Fin.ext rfl
            rw [h1, Fin.append_left, Fin.append_left]
          · have h1 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := Fin.ext rfl
            rw [h1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
      rwa [hvec]

/-- Coordinate reindexing along ANY map `σ : Fin m → Fin n` preserves definability! -/
lemma preimage_reindex (M : OMinimalStructure) {m n : ℕ} (σ : Fin m → Fin n)
    {A : Set (Fin m → ℝ)} (hA : M.IsDefinable A) :
    M.IsDefinable {x : Fin n → ℝ | (fun i : Fin m => x (σ i)) ∈ A} := by
  let B : Set (Fin (n + m) → ℝ) :=
    {z : Fin (n + m) → ℝ | (fun i : Fin m => z (Fin.natAdd n i)) ∈ A} ∩
    ⋂ i : Fin m, {z : Fin (n + m) → ℝ | z (Fin.natAdd n i) = z (Fin.castAdd m (σ i))}
  have hB : M.IsDefinable B := by
    refine M.inter_mem (M.cyl_left_iter n hA) ?_
    have hfin : (⋂ i : Fin m, {z : Fin (n + m) → ℝ | z (Fin.natAdd n i) = z (Fin.castAdd m (σ i))}) =
        ⋂ i ∈ (Finset.univ : Finset (Fin m)),
          {z : Fin (n + m) → ℝ | z (Fin.natAdd n i) = z (Fin.castAdd m (σ i))} := by
      ext z; simp
    rw [hfin]
    exact M.finset_biInter_mem Finset.univ _ fun i _ => M.eq_coord_mem (n + m) _ _
  have hproj := M.proj_iter m hB
  convert hproj using 1
  ext x
  simp only [Set.mem_ofPred_eq, B, mem_inter_iff, mem_iInter]
  constructor
  · intro hx
    refine ⟨fun i => x (σ i), ?_, ?_⟩
    · convert hx using 1; ext i; simp [Fin.append, Fin.addCases]
    · intro i; simp [Fin.append, Fin.addCases]
  · rintro ⟨y, hyA, hyeq⟩
    have hy_val : ∀ i : Fin m, y i = x (σ i) := by
      intro i
      have h := hyeq i
      simpa [Fin.append, Fin.addCases] using h
    convert hyA using 1
    ext i
    rw [← hy_val i]
    simp [Fin.append, Fin.addCases]

end OMinimalStructure

end SurfaceCycles
