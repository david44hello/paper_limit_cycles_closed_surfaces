-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Transfer
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Stability
open MeasureTheory

variable {ι : Type*} {L : Filter ι}

private theorem tendsto_via {f g e : ι → ℝ} {y : ℝ}
    (hg : Tendsto g L (𝓝 y)) (he : Tendsto e L (𝓝 0))
    (h : ∀ᶠ i in L, |f i - g i| ≤ e i) : Tendsto f L (𝓝 y) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => g i - e i) L (𝓝 y) by simpa using hg.sub he)
    (show Tendsto (fun i => g i + e i) L (𝓝 y) by simpa using hg.add he) ?_ ?_
  · filter_upwards [h] with i hi
    linarith [(abs_le.mp hi).1]
  · filter_upwards [h] with i hi
    linarith [(abs_le.mp hi).2]

/-- The perturbed endpoint and its derivative converge jointly with the
initial value, even when both ends of the time interval move. -/
theorem tracking (variation : FirstVariation)
    {f : ι → Scalar} {g : Scalar} {a b : ι → ℝ} {u K : ℝ → ℝ} {r M x y D : ℝ}
    (hr : 0 < r)
    (ht : ∀ᶠ i in L, Tube (f i) (a i) (b i) u K r M ∧ Ready g (a i) (b i) u)
    (ha : Tendsto (fun i => u (a i)) L (𝓝 x))
    (hb : Tendsto (fun i => u (b i)) L (𝓝 y))
    (hd : Tendsto (fun i => logDerivative g (a i) (b i) u) L (𝓝 D))
    (he : Tendsto (fun i => errorSize (f i) g (a i) (b i) u) L (𝓝 0))
    (he' : Tendsto (fun i => errorSize (dx (f i)) (dx g) (a i) (b i) u) L (𝓝 0)) :
    let F := fun i => terminalMap (f i) (a i) (b i)
    (∀ᶠ p : ι × ℝ in L ×ˢ 𝓝 x, ∃ v,
      Ready (f p.1) (a p.1) (b p.1) v ∧ v (a p.1) = p.2 ∧ v (b p.1) = F p.1 p.2 ∧
      (∀ t ∈ Icc (a p.1) (b p.1), |v t-u t| < r) ∧
      HasDerivAt (F p.1) (exp (logDerivative (f p.1) (a p.1) (b p.1) v)) p.2) ∧
    Tendsto (fun p : ι × ℝ => F p.1 p.2) (L ×ˢ 𝓝 x) (𝓝 y) ∧
    Tendsto (fun p : ι × ℝ => deriv (F p.1) p.2) (L ×ˢ 𝓝 x) (𝓝 (exp D)) := by
  intro F
  let L' := L ×ˢ 𝓝 x
  let err := fun p : ι × ℝ => deviation (f p.1) g (a p.1) (b p.1) u p.2 M
  let derr := fun p : ι × ℝ => M * err p +
    errorSize (dx (f p.1)) (dx g) (a p.1) (b p.1) u
  have hfst : Tendsto Prod.fst L' L := tendsto_fst
  have hsnd : Tendsto Prod.snd L' (𝓝 x) := tendsto_snd
  have herr : Tendsto err L' (𝓝 0) := by
    simpa [err,deviation,Function.comp_def] using
      ((((hsnd.sub (ha.comp hfst)).abs).add (he.comp hfst)).mul_const (exp M))
  have hderr : Tendsto derr L' (𝓝 0) := by
    simpa [derr,Function.comp_def] using (herr.const_mul M).add (he'.comp hfst)
  have hnear : ∀ᶠ p : ι × ℝ in L', ∃ v,
      Ready (f p.1) (a p.1) (b p.1) v ∧ v (a p.1) = p.2 ∧ v (b p.1) = F p.1 p.2 ∧
      (∀ t ∈ Icc (a p.1) (b p.1), |v t-u t| ≤ err p) ∧
      HasDerivAt (F p.1) (exp (logDerivative (f p.1) (a p.1) (b p.1) v)) p.2 ∧
      |logDerivative (f p.1) (a p.1) (b p.1) v -
        logDerivative g (a p.1) (b p.1) u| ≤ derr p ∧ a p.1 < b p.1 := by
    filter_upwards [hfst.eventually ht, herr.eventually (gt_mem_nhds hr)] with p h hp
    obtain ⟨v,hv,heq,hbnd,hdiff⟩ := track h.1 h.2 p.2 hp
    have he' := ready_unique h.1.ab hv
    have hder := variation _ _ _ h.1.ab v hv
    rw [heq] at he' hder
    exact ⟨v,hv,heq,he'.symm,hbnd,hder,hdiff,h.1.ab⟩
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hnear,herr.eventually (gt_mem_nhds hr)] with p hp he
    obtain ⟨v,hv,h0,h1,hb,hD,_⟩ := hp
    exact ⟨v,hv,h0,h1,fun t ht => (hb t ht).trans_lt he,hD⟩
  · apply tendsto_via (hb.comp hfst) herr
    filter_upwards [hnear] with p hp
    obtain ⟨v,_,_,h1,hb,_,_,hab⟩ := hp
    rw [← h1]
    exact hb _ (right_mem_Icc.mpr hab.le)
  · let d := fun p : ι × ℝ => deriv (F p.1) p.2
    have hlog : Tendsto (fun p => log (d p)) L' (𝓝 D) := by
      apply tendsto_via (hd.comp hfst) hderr
      filter_upwards [hnear] with p hp
      obtain ⟨v,_,_,_,_,hder,he,_⟩ := hp
      simp only [d,hder.deriv,Real.log_exp]
      exact he
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
    filter_upwards [hnear] with p hp
    obtain ⟨v,_,_,_,_,hder,_⟩ := hp
    simp only [Function.comp_apply,d,hder.deriv,Real.log_exp]

end Stability

end Periodic
