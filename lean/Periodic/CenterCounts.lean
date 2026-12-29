-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Center
public import Periodic.Reversal
public import Periodic.PeriodExpansion
public import Periodic.Bounds
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open scoped ContDiff
namespace Center

theorem global_center {d : ℕ} {A B : ℝ → ℝ} (hA : Poly d A) (hB : Poly d B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0:ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ κ ρ τ : ℝ, 0 < ρ →
      CenterAtZero (field d A B κ δ ε ρ τ) := by
  obtain ⟨ε₀, hε₀, hb⟩ := normalized_bounds hA hB hδ
  refine ⟨ε₀, hε₀, fun ε hε κ ρ τ hρ => ?_⟩
  have heq := funext (field_eq_smul_normalized d A B κ ε ρ τ hδ.le)
  rw [heq]
  exact Reversal.centerAtZero (normalized_contDiff hA hB hδ.le ε ∞)
    (normalized_reversible d A B δ ε) (by simp [normalized])
    (fun z => (hb ε hε z).1) (fun z hz => (hb ε hε z).2 hz)
    _ (speed_contDiff d κ δ ε ρ τ ∞) (fun z => speed_pos d κ ε τ hδ.le hρ z.1 z.2)

def C2Close (l r η : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc l r, |f x - g x| < η ∧ |deriv f x - deriv g x| < η ∧
    |deriv (deriv f) x - deriv (deriv g) x| < η

theorem C2Close.trans {l r η η' η'' : ℝ} {f g h : ℝ → ℝ}
    (h₁ : C2Close l r η f g) (h₂ : C2Close l r η' g h) (he : η + η' ≤ η'') :
    C2Close l r η'' f h := by
  have aux {a b c : ℝ} (h : |a-b| < η) (k : |b-c| < η') : |a-c| < η'' :=
    (abs_sub_le a b c).trans_lt ((add_lt_add h k).trans_le he)
  intro x hx
  obtain ⟨ha,hb,hc⟩ := h₁ x hx
  obtain ⟨ha',hb',hc'⟩ := h₂ x hx
  exact ⟨aux ha ha',aux hb hb',aux hc hc'⟩

def Scaled (ρ κ : ℝ) (T : ℝ → ℝ) (x : ℝ) : ℝ := (ρ*T x/π-2)/κ

theorem scaled_deriv {T : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ T x) (ρ κ : ℝ) :
    deriv (Scaled ρ κ T) x = ρ * deriv T x / π / κ :=
  ((((h.hasDerivAt.const_mul ρ).div_const π).sub_const 2).div_const κ).deriv

theorem scaled_second {T : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 T x) (ρ κ : ℝ) :
    deriv (deriv (Scaled ρ κ T)) x = ρ * deriv (deriv T) x / π / κ := by
  have he : deriv (Scaled ρ κ T) =ᶠ[𝓝 x] fun y => ρ * deriv T y / π / κ := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact scaled_deriv (hy.differentiableAt (by simp)) _ _
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (deriv T) x :=
    (h.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (((hd.hasDerivAt.const_mul ρ).div_const π).div_const κ).deriv

def ChartFamily (V : Field) (l r : ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ q S, InjOn S (Ioo l r) ∧ ∀ x ∈ Ioo l r, PeriodChart V q T x (S x)

def Levels (f : ℝ → ℝ) (l r : ℝ) (N : ℕ) : Prop :=
  (∃ u : Fin N → ℝ, StrictMono u ∧
    ∀ i, u i ∈ Ioo l r ∧ 0 < u i ∧ f (u i) = 0 ∧ deriv f (u i) ≠ 0) ∧
  (∃ v : Fin (N-1) → ℝ, StrictMono v ∧ ∀ i, v i ∈ Ioo l r ∧ 0 < v i ∧
    deriv f (v i) = 0 ∧ deriv (deriv f) (v i) ≠ 0)

theorem count_levels {V : Field} {N : ℕ} {T : ℝ → ℝ} {l r ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hc : ChartFamily V l r T)
    (hlv : Levels (Scaled ρ κ T) l r N) :
    (∃ t > 0, Many (RegularAt V t) N) ∧ Many (Critical V) (N-1) := by
  obtain ⟨q,S,hin,hs⟩ := hc
  obtain ⟨⟨u,hu,hU⟩,⟨v,hv,hV⟩⟩ := hlv
  constructor
  · refine ⟨2*π/ρ, by positivity, S ∘ u, ?_, ?_⟩
    · intro i j hij
      exact hu.injective (hin (hU i).1 (hU j).1 hij)
    intro i
    obtain ⟨hi,_,he,hd⟩ := hU i
    have h := hs _ hi
    refine ⟨q,T,u i,h,?_,?_⟩
    · unfold Scaled at he
      have ht := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hκ.ne')
      field_simp at ht ⊢
      nlinarith
    · rw [scaled_deriv (h.2.1.differentiableAt (by simp))] at hd
      exact fun hz => hd (by simp [hz])
  · refine ⟨S ∘ v, ?_, ?_⟩
    · intro i j hij
      exact hv.injective (hin (hV i).1 (hV j).1 hij)
    intro i
    obtain ⟨hi,_,he,hd⟩ := hV i
    have h := hs _ hi
    rw [scaled_deriv (h.2.1.differentiableAt (by simp))] at he
    rw [scaled_second h.2.1] at hd
    refine ⟨q,T,v i,h,?_,fun hz => hd (by simp [hz])⟩
    simpa [div_eq_zero_iff, hρ.ne', Real.pi_ne_zero, hκ.ne'] using he

end Center

end Periodic
