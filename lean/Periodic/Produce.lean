-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Transport
public import Periodic.Upper
public import Periodic.Reciprocal
public import Periodic.ChangeCut
public import Periodic.ArcScale
public import Periodic.Flow
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic.Shooting

/-- The return map is obtained by adding the initial value back to the displacement.
The first variation of the analytic flow gives its derivative at a closed solution. -/
private theorem simple_of_multiplier (flow : AnalyticIVP) {f : Scalar} {T : ℝ} {u : ℝ → ℝ}
    (hT : 0 < T) (ha : ∀ z, AnalyticAt ℝ (Function.uncurry f) z)
    (hu : Solves f 0 T u) (hc : u T = u 0) (hm : exp (exponent f T u) ≠ 1) :
    Simple f T (u 0) := by
  let G : Family := fun _ => f
  obtain ⟨U, hU⟩ := flow G T hT
  have hag : ∀ t ∈ Icc 0 T, AnalyticAt ℝ (Family.atPoint G) (0,t,u t) := by
    intro t _
    have hs : AnalyticAt ℝ (@Prod.snd ℝ Plane) ((0 : ℝ),t,u t) := analyticAt_snd
    exact (ha _).comp hs
  obtain ⟨he, _, hv, _⟩ := hU u hu hag
  have hnear : ∀ᶠ y in 𝓝 (u 0), ValidMotion G T U (0,y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hv
  have hex : exponent f T (U (0,u 0)) = exponent f T u :=
    ArcScale.exponent_congr f (a := 0) (b := T) (by rwa [uIcc_of_le hT.le])
  refine ⟨⟨u, hu, rfl, hc⟩, fun y => U (0,y) T, (he (right_mem_Icc.mpr hT.le)).trans hc,
    ?_, exp (exponent f T u), ?_, hm⟩
  · filter_upwards [hnear] with y hy
    exact ⟨U (0,y), hy.2.1, hy.1, rfl⟩
  · have hd : HasDerivAt (displacement U T 0) (exp (exponent f T (U (0,u 0))) - 1) (u 0) :=
      hv.self_of_nhds.2.2
    simpa only [displacement, Pi.add_def, sub_add_cancel, hex] using hd.add (hasDerivAt_id' (u 0))

/-- A closed shot extends across the cut with the same nonzero variational exponent. -/
private theorem extend_match {f : Scalar} {a b : ℝ}
    (hf : ∀ v, Function.Periodic (fun t => f t v) turn)
    (hm : ∃ E, ArcScale.Path f b (b + turn) a a E ∧ E ≠ 0) :
    ∃ z : ℝ → ℝ, Function.Periodic z turn ∧ (∀ t, 0 < z t) ∧
      (∀ t, HasDerivAt z (f t (z t)) t) ∧ z b = a ∧ exponent f turn z ≠ 0 := by
  obtain ⟨E, ⟨u, ⟨hu, hp, _⟩, rfl, hc, rfl⟩, hne⟩ := hm
  rw [uIcc_of_le (le_add_of_nonneg_right turn_pos.le)] at hu hp
  exact ChangeCut.extend_from_cut hf (u := u) (b := b)
    (fun t ht => ⟨hp t ht, hu t ht⟩) hc hne

variable {q : ℕ} {g H : ℝ → ℝ} {K : Kernel} {N : ℝ}

/-- Both changes of state reverse strict order on the positive half-line. -/
private theorem coordinate_strictAnti (K : Kernel) {h : ℝ} (hh : 0 < h) (hn : 0 < N) :
    StrictAntiOn (Transport.coordinate K N h) (Ioi 0) := by
  intro v hv w _ hvw
  change 0 < v at hv
  cases K with
  | reciprocal =>
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hn) (add_pos hv hh) (add_lt_add_left hvw h)
  | radical =>
    have hr := add_pos_of_pos_of_nonneg hv (sq_nonneg h)
    exact div_lt_div_of_pos_left hn (mul_pos two_pos (Real.sqrt_pos.mpr hr))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hr.le (add_lt_add_left hvw _)) two_pos)

/-- Differentiating the state coordinate gives the Abel equation. In the radical
case the same computation places the graph strictly below the reciprocal solution. -/
private theorem change_state {z : ℝ → ℝ} {t : ℝ} (hH : Trig q H) (hh : 0 < H t)
    (hn : 0 < N) (hz : 0 < z t)
    (hd : HasDerivAt z (Transport.field K g H N t (z t)) t) :
    let u := Transport.x K H N z
    0 < u t ∧
      HasDerivAt u (abel (Transport.cubic K g H N) (Transport.quadratic K g H N) t (u t)) t ∧
      (K = .radical → u t < 1 / Profile.P H N t) := by
  have hH' := (Profile.trig_differentiable hH t).hasDerivAt
  cases K with
  | reciprocal =>
    have hd' : HasDerivAt z (-N * g t / (z t + H t)) t := by
      simpa only [Transport.field, Kernel.eval, mul_one_div] using hd
    exact ⟨div_pos (Real.sqrt_pos.mpr hn) (add_pos hz hh),
      reciprocalChange (g t) N z H t _ hn hz hh.le hH' hd', by simp⟩
  | radical =>
    obtain ⟨hx, hlt⟩ := radicalChange (g t) N z H t _ hn hz hh hH' hd
    have hr := add_pos_of_pos_of_nonneg hz (sq_nonneg (H t))
    refine ⟨div_pos hn (mul_pos two_pos (Real.sqrt_pos.mpr hr)), ?_, fun _ => hlt⟩
    simp only [abel, Transport.cubic, Profile.A, Profile.deriv_P hH]
    exact hx

/-- Closed matches with nonzero exponent give distinct positive simple Abel graphs.
The reciprocal change gives a quadratic coefficient of mean zero. The radical
change allows the upper reciprocal graph to be made simple by perturbation. -/
theorem produce {e q d n : ℕ} {g H : ℝ → ℝ} {K : Kernel} {b N : ℝ}
    (flow : AnalyticIVP) (hg : Trig e g) (hs : BothSigns g) (hH : Trig q H)
    (hh : ∀ t, 0 < H t) (hn : 0 < N) (hd : 2 * max q e ≤ d)
    (hm : Many (fun x => ∃ E, ArcScale.Path (Transport.field K g H N) b (b + turn) x x E ∧
      E ≠ 0) n) :
    match K with
    | .reciprocal => WithCubic g d n
    | .radical => WithQuadratic g d n := by
  have hgper : Function.Periodic g turn := Profile.trig_periodic hg
  have hHper : Function.Periodic H turn := Profile.trig_periodic hH
  have hf : ∀ v, Function.Periodic (fun t => Transport.field K g H N t v) turn := by
    intro v t
    simp only [Transport.field, hgper t, hHper t]
  obtain ⟨a, ha, hm⟩ := hm
  choose z hzper hzpos hdz hzb hne using fun i => extend_match hf (hm i)
  let u := fun i => Transport.x K H N (z i)
  let f := abel (Transport.cubic K g H N) (Transport.quadratic K g H N)
  have htrig : TrigEquation 3 d f := by
    cases K with
    | reciprocal =>
      exact abel_trig (Profile.trig_mono hg (by omega))
        (Profile.trig_mono (Profile.trig_B hH N) (by omega))
    | radical =>
      exact abel_trig (Profile.trig_mono (Profile.trig_A (Profile.trig_P hH N) hg) (by omega))
        (Profile.trig_mono hg (by omega))
  have hanalytic := analyticEquation htrig
  have huper (i) : Function.Periodic (u i) turn := by
    intro t
    simp only [u, Transport.x, hHper t, hzper i t]
  have hchange (i) (t) := change_state hH (hh t) hn (hzpos i t) (hdz i t)
  have hupos (i) (t) : 0 < u i t := (hchange i t).1
  have hdu (i) (t) : HasDerivAt (u i) (f t (u i t)) t := (hchange i t).2.1
  -- Distinctness at the shooting cut transfers to zero by uniqueness for the Abel equation.
  have hinj : Function.Injective (fun i => u i 0) := by
    intro i j hij
    have heq : u i b = u j b := by
      by_contra hneq
      exact ChangeCut.ne_at_zero_of_ne_at (fun t v _ => hanalytic (t,v))
        (huper i) (hupos i) (hdu i) (huper j) (hupos j) (hdu j) hneq hij
    apply ha
    rw [← hzb i, ← hzb j]
    exact (coordinate_strictAnti K (hh b) hn).injOn (hzpos i b) (hzpos j b) heq
  have hgraph (i) : PositiveGraph f turn (u i) := by
    have hu : Solves f 0 turn (u i) := fun t _ => hdu i t
    have hclose : u i turn = u i 0 := by simpa only [zero_add] using huper i 0
    refine ⟨hu, hclose, fun t _ => hupos i t,
      simple_of_multiplier flow turn_pos hanalytic hu hclose ?_⟩
    have hz : Solves (Transport.field K g H N) 0 turn (z i) := fun t _ => hdz i t
    have hzc : z i turn = z i 0 := by simpa only [zero_add] using hzper i 0
    have hex : exponent f turn (u i) = exponent (Transport.field K g H N) turn (z i) :=
      Transport.exponent_eq hg hH hh hn hz hzc (fun t _ => hzpos i t)
    rw [Ne, Real.exp_eq_one_iff, hex]
    exact hne i
  cases K with
  | reciprocal =>
    refine ⟨Profile.B H N, Profile.trig_mono (Profile.trig_B hH N) (by omega),
      ?_, u, hinj, hgraph⟩
    simpa only [turn, zero_add] using Profile.integral_B_eq_zero hH N 0
  | radical =>
    exact Upper.withQuadratic flow (Profile.trig_P hH N) hg (Profile.P_pos hh hn) hs
      (u := u) hinj (fun i => ⟨hgraph i, fun t _ => (hchange i t).2.2 rfl⟩) d hd

end Periodic.Shooting
