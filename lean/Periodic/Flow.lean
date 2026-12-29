-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.RigidPath
public import Periodic.Shift
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open scoped ContDiff

abbrev Family := ℝ → Scalar
abbrev Motion := Plane → ℝ → ℝ

def Family.atPoint (G : Family) (z : ℝ × ℝ × ℝ) := G z.1 z.2.1 z.2.2

def exponent (g : Scalar) (T : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, deriv (g t) (u t)

def displacement (U : Motion) (T : ℝ) : Scalar := fun p y => U (p,y) T - y

def ValidMotion (G : Family) (T : ℝ) (U : Motion) (z : Plane) : Prop :=
  U z 0 = z.2 ∧ Solves (G z.1) 0 T (U z) ∧
  HasDerivAt (displacement U T z.1) (exp (exponent (G z.1) T (U z)) - 1) z.2

/-- Analytic dependence on initial data and one real parameter, with the two
scalar first variation formulas. The parameter formula here is specialized
to additive forcing. Only a neighborhood of each compact trajectory is used. -/
def AnalyticIVP : Prop :=
  ∀ (G : Family) (T : ℝ), 0 < T → ∃ U : Motion, ∀ u : ℝ → ℝ,
    Solves (G 0) 0 T u →
    (∀ t ∈ Icc 0 T, AnalyticAt ℝ (Family.atPoint G) (0,t,u t)) →
    EqOn (U (0,u 0)) u (Icc 0 T) ∧
    AnalyticAt ℝ (Function.uncurry (displacement U T)) (0,u 0) ∧
    (∀ᶠ z in 𝓝 ((0,u 0) : Plane), ValidMotion G T U z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 ((0,u 0) : Plane), ∀ t ∈ Icc 0 T, |U z t| ≤ C) ∧
    ((∀ p t y, G p t y = G 0 t y + p) →
      deriv (fun p => displacement U T p (u 0)) 0 =
        ∫ t in (0:ℝ)..T, exp (∫ s in t..T, deriv (G 0 s) (u s)))

/-- The planar multiplier criterion for isolation of a periodic orbit. -/
def FloquetIsolation : Prop :=
  ∀ (V : Field) (T : ℝ) (γ : ℝ → Plane), ContDiff ℝ 1 V → IsPath V γ →
    LeastPeriod γ T → (∫ t in (0:ℝ)..T, divergence V (γ t)) ≠ 0 →
    LimitCycle V (range γ)

def SimplePath (g : Scalar) (T x : ℝ) : Prop :=
  ∃ u, Solves g 0 T u ∧ u 0 = x ∧ u T = x ∧ exponent g T u ≠ 0

theorem turn_pos : 0 < turn := mul_pos (by norm_num) pi_pos

theorem Deg.analytic {k d : ℕ} {g : Scalar} (hg : Deg k d g) (z : Plane) :
    AnalyticAt ℝ (Function.uncurry g) z := by
  induction hg with
  | const => exact analyticAt_const
  | fst => exact analyticAt_fst
  | snd => exact analyticAt_snd
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | mono _ _ h => exact h

theorem analyticEquation {n d : ℕ} {g : Scalar} (hg : TrigEquation n d g) (z : Plane) :
    AnalyticAt ℝ (Function.uncurry g) z := by
  obtain ⟨a, ha, rfl⟩ := hg
  change AnalyticAt ℝ (fun z : Plane => ∑ j, a j z.1 * z.2 ^ j.val) z
  apply Finset.analyticAt_fun_sum
  intro j _
  obtain ⟨A,hA,hj⟩ := ha j
  simp_rw [hj]
  have ht : AnalyticAt ℝ (fun p : Plane => (cos p.1, sin p.1)) z :=
    (Real.analyticAt_cos.comp analyticAt_fst).prod (Real.analyticAt_sin.comp analyticAt_fst)
  exact ((hA.analytic _).comp ht).mul (analyticAt_snd.pow _)

theorem analyticF {n d : ℕ} {A : Fin (n+1) → Scalar} (hA : ∀ j, Deg 1 d (A j))
    (p t u : ℝ) (hu : 0 < 1 + p*u) :
    AnalyticAt ℝ (Family.atPoint (RigidPath.F A)) (p,t,u) := by
  let z := (p,t,u)
  let B := fun w : ℝ × ℝ × ℝ => 1 + w.1 * w.2.2
  have ht : AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hu' : AnalyticAt ℝ (fun w : ℝ × ℝ × ℝ => w.2.2) z := analyticAt_snd.comp analyticAt_snd
  have hb : AnalyticAt ℝ B z := analyticAt_const.add (analyticAt_fst.mul hu')
  have hs : AnalyticAt ℝ (fun w => √(B w)) z :=
    (hb.contDiffAt.sqrt (show B z ≠ 0 from hu.ne') (n := ω)).analyticAt
  let q := fun w : ℝ × ℝ × ℝ => (√(B w)*cos w.2.1, √(B w)*sin w.2.1)
  have hq : AnalyticAt ℝ q z := 
    (hs.mul (Real.analyticAt_cos.comp ht)).prod (hs.mul (Real.analyticAt_sin.comp ht))
  change AnalyticAt ℝ (fun w => B w * ∑ j, A j (q w).1 (q w).2 * w.2.2 ^ j.val) z
  apply hb.mul
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (((hA j).analytic _).comp hq).mul (hu'.pow _)

theorem positive_variation {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    0 < ∫ t in (0:ℝ)..T, exp (∫ s in t..T, f s) := by
  have hi : MeasureTheory.IntegrableOn f (uIcc 0 T) := (by
    rw [uIcc_of_le hT.le]; exact hf.integrableOn_Icc)
  have he := Real.continuous_exp.comp_continuousOn (intervalIntegral.continuousOn_primitive_interval_left hi)
  rw [uIcc_of_le hT.le] at he
  exact intervalIntegral.integral_pos hT he (fun _ _ => (exp_pos _).le)
    ⟨0, left_mem_Icc.mpr hT.le, exp_pos _⟩

theorem analytic_deriv_along {g : Scalar} {T : ℝ} {u : ℝ → ℝ}
    (hg : ∀ z, AnalyticAt ℝ (Function.uncurry g) z) (hu : Solves g 0 T u) :
    ContinuousOn (fun t => deriv (g t) (u t)) (Icc 0 T) := by
  have hd : Continuous (fun z => fderiv ℝ (Function.uncurry g) z (0,1)) :=
    continuous_iff_continuousAt.2 fun z => (hg z).fderiv.continuousAt.clm_apply continuousAt_const
  have hp : ContinuousOn (fun t => (t,u t)) (Icc 0 T) :=
    continuousOn_id.prodMk (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
  refine (hd.comp_continuousOn hp).congr ?_
  intro t _
  have h : HasDerivAt (fun x => (t,x)) (0,1) (u t) :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)
  exact ((hg (t,u t)).differentiableAt.hasFDerivAt.comp_hasDerivAt (u t) h).deriv

end Periodic
