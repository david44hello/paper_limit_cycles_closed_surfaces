-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Bounds
public import Periodic.FirstDerivative
public import Periodic.RigSection
public import Periodic.Persistence
public import Periodic.Extension
public import Periodic.Ordering
public import Periodic.AbelUniqueness
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open RigidPath

theorem FieldDeg.smooth {d : ℕ} {V : Field} (hv : FieldDeg d V) :
    ContDiff ℝ 1 V := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (hv.1.analytic z).contDiffAt.prodMk (hv.2.analytic z).contDiffAt

theorem time_periodic {n : ℕ} (A : Fin (n+1) → Scalar) (ε x : ℝ) :
    Function.Periodic (fun t => F A ε t x) turn := by
  intro t
  simp only [turn, F, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem fixed_analytic {n d : ℕ} {A : Fin (n+1) → Scalar} (hA : ∀ j, Deg 1 d (A j))
    (p t u : ℝ) (hu : 0 < 1+p*u) :
    AnalyticAt ℝ (Function.uncurry (F A p)) (t,u) := by
  have h : AnalyticAt ℝ (fun z : Plane => (p,z)) (t,u) := analyticAt_const.prod analyticAt_id
  exact (analyticF hA p t u hu).comp h

theorem realize_nested (iso : SimpleSection) {n d N : ℕ}
    {A : Fin (n+1) → Scalar} (hA : ∀ j, Deg 1 d (A j))
    {ε l h : ℝ} (hε : 0 < ε) (hs : Many (AnnularPath (F A ε) ε l h) N) :
    Nested (rigid (R A ε)) N l h := by
  obtain ⟨x, hx, hx'⟩ := hs
  obtain ⟨σ, hσ⟩ := sort_fin x hx
  have whole (i : Fin N) :
      ∃ u : ℝ → ℝ, u 0 = x (σ i) ∧ Function.Periodic u turn ∧
        (∀ t, HasDerivAt u (F A ε t (u t)) t) ∧ exponent (F A ε) turn u ≠ 0 ∧
        ∀ t, 0 < 1+ε*u t ∧ √(1+ε*u t) ∈ Ioo l h := by
    obtain ⟨v,hv,h0,hT,hn,hwin⟩ := hx' (σ i)
    obtain ⟨u,he,hp,hu,hr⟩ := extend_closed turn_pos (time_periodic A ε) hv hT
    refine ⟨u, (he (left_mem_Icc.mpr turn_pos.le)).trans h0, hp, hu, ?_, ?_⟩
    · rwa [exponent_congr turn_pos he]
    · intro t
      obtain ⟨s,hs,heq⟩ := hr t
      rw [heq]
      exact hwin s hs
  choose u h0 hp hu hn hw using whole
  refine ⟨fun i t => √(1+ε*u i t), ?_, ?_⟩
  · intro i
    obtain ⟨hpath, hperiod⟩ := isPath_leastPeriod (hp i) (hu i) hε (fun t => (hw i t).1)
    have hdiv := ne_of_eq_of_ne
      (integral_divergence_radial hA hε (u := u i) (fun t => (hw i t).1)) (hn i)
    have hcont : Continuous (u i) := continuous_iff_continuousAt.2 fun t => (hu i t).continuousAt
    exact ⟨by fun_prop, fun t => by simp only [hp i t], fun t => (hw i t).2,
      rigid_path_isolated iso Stability.first_variation hA hε (hp i) (hu i)
        (fun t => (hw i t).1) (hn i),
      _,hpath,hperiod,rfl,hdiv⟩
  · intro i j hij t
    obtain ⟨s,hs,he⟩ := periodic_reduce turn_pos t
    have hlt : u i 0 < u j 0 := by rw [h0 i,h0 j]; exact hσ hij
    have horder := order_paths (g := F A ε) (fun r _ => hu i r) (fun r _ => hu j r)
      (fun r _ => fixed_analytic hA ε r _ (hw i r).1) hlt s hs
    simp only [he _ (hp i), he _ (hp j)]
    exact Real.sqrt_lt_sqrt (hw i s).1.le (by gcongr)

theorem rigid_realization (flow : AnalyticIVP) (iso : SimpleSection) : RigidRealization := by
  intro n d g hg N hn l h hl hl' hh
  obtain ⟨a,hs⟩ := shift_simple_paths flow turn_pos (analyticEquation hg) hn
  obtain ⟨b,hb,he⟩ := shifted_trig hg a
  choose A hA ha using hb
  rw [he, ← F_zero_of_coefficients ha] at hs
  obtain ⟨ε,hε,hpers⟩ := radial_persistence flow hA hs hl hl' hh
  exact ⟨R A ε, deg_R hA ε, fieldDeg hA ε, realize_nested iso hA hε hpers⟩

/-- The finite-selection statement and the numerical comparison use no
assumption on finiteness of the planar Hilbert numbers. -/
theorem rigid_theorem (flow : AnalyticIVP) (iso : SimpleSection) :
    RigidRealization ∧ RigidComparison :=
  ⟨rigid_realization flow iso, rigid_comparison (rigid_realization flow iso)⟩

theorem rigid_lower (realize : RigidRealization) (trig : TrigLower) : RigidLower := by
  obtain ⟨a,ha,hg⟩ := trig
  have hs : BothSigns cos := ⟨⟨π, by simp⟩, ⟨0, by simp⟩⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hg cos ⟨1,Profile.trig_cos⟩ hs)
  obtain ⟨c,hc,hres⟩ := rescale a ha
  refine ⟨c,hc,?_⟩
  filter_upwards [hres n] with D hD
  obtain ⟨d,hd,hdeg,hcount⟩ := hD
  obtain ⟨hcos,⟨N,hN,B,hB,_,hm⟩,_⟩ := hn d hd
  have lift (l h : ℝ) (hl : 0 ≤ l) (h1 : l < 1) (hh : 1 < h) :
      ∃ R, Deg 1 (D-1) R ∧ FieldDeg D (rigid R) ∧ Nested (rigid R) N l h := by
    obtain ⟨R,hR,hV,hc⟩ := realize 3 d _ (abel_trig hcos hB)
      N (abel_isolated hcos hB hm) l h hl h1 hh
    exact ⟨R,hR.mono (by omega),hV.mono (by omega),hc⟩
  obtain ⟨R,hR,hV,hc'⟩ := lift 0 2 le_rfl (by norm_num) (by norm_num)
  exact ⟨N,by linarith,nested_le hR hV hc' le_rfl,lift⟩

end Periodic
