-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Defs
public import Periodic.Tilt
@[expose] public section
noncomputable section

open Set Filter Topology

namespace Periodic.Matches

variable {F G : ℝ → ℝ} {N : ℕ}

/-- Enclose the finitely many chosen matches strictly inside a positive interval.
Choosing the endpoints by eventual inequalities also works for an empty selection. -/
private theorem exists_regular_interval (h : Many (Cross F G) N) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Tilt.HasRegularLevel (F - G) (Ioo a b) 0 N := by
  obtain ⟨x, hinj, hx⟩ := h
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hleft : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, a < x i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hx i).1)
  obtain ⟨a, ha, hax⟩ := (hpos.and hleft).exists
  have hright : ∀ᶠ b in atTop, ∀ i, x i < b :=
    eventually_all.mpr fun i => eventually_gt_atTop (x i)
  obtain ⟨b, hab, hxb⟩ := ((eventually_gt_atTop a).and hright).exists
  refine ⟨a, b, ha, hab, Tilt.HasRegularLevel.of_injective hinj fun i => ?_⟩
  obtain ⟨_, heq, d, hd, hne⟩ := hx i
  exact ⟨⟨hax i, hxb i⟩, sub_eq_zero.mpr heq, fun hz => hne (hd.deriv.symm.trans hz)⟩

/-- Simple positive matches persist when both maps and their input derivatives
converge uniformly on every compact positive interval. The eventual hypotheses
may depend on the interval. Any additional property `P` valid throughout it
holds at all the selected perturbed matches. -/
theorem eventually_many_cross {Fp Gp : ℝ → ℝ → ℝ} {P : ℝ → ℝ → Prop}
    (h : Many (Cross F G) N)
    (hF : DifferentiableOn ℝ F (Ioi 0)) (hG : DifferentiableOn ℝ G (Ioi 0))
    (hdF : ContinuousOn (deriv F) (Ioi 0)) (hdG : ContinuousOn (deriv G) (Ioi 0))
    (happrox : ∀ a b : ℝ, 0 < a → a < b →
      (∀ᶠ p in atTop, DifferentiableOn ℝ (Fp p) (Icc a b) ∧
        DifferentiableOn ℝ (Gp p) (Icc a b) ∧ ∀ x ∈ Icc a b, P p x) ∧
      TendstoUniformlyOn Fp F atTop (Icc a b) ∧
      TendstoUniformlyOn Gp G atTop (Icc a b) ∧
      TendstoUniformlyOn (fun p => deriv (Fp p)) (deriv F) atTop (Icc a b) ∧
      TendstoUniformlyOn (fun p => deriv (Gp p)) (deriv G) atTop (Icc a b)) :
    ∀ᶠ p in atTop, Many (fun x => Cross (Fp p) (Gp p) x ∧ P p x) N := by
  obtain ⟨a, b, ha, hab, hlevel⟩ := exists_regular_interval h
  obtain ⟨hevent, hFp, hGp, hdFp, hdGp⟩ := happrox a b ha hab
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  -- On the interior, differentiability on the closed interval gives ordinary derivatives.
  have hderiv {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Icc a b))
      (hg : DifferentiableOn ℝ g (Icc a b)) :
      EqOn (deriv (f - g)) (deriv f - deriv g) (Ioo a b) := by
    intro x hx
    have hnb : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    exact deriv_sub (hf.differentiableAt hnb) (hg.differentiableAt hnb)
  have hd := hderiv (hF.mono hsub) (hG.mono hsub)
  have hc : ContinuousOn (deriv (F - G)) (Ioo a b) :=
    ((hdF.sub hdG).mono (Ioo_subset_Icc_self.trans hsub)).congr hd
  have hconv : TendstoUniformlyOn (fun p => deriv (Fp p - Gp p)) (deriv (F - G))
      atTop (Ioo a b) := by
    refine (((hdFp.sub hdGp).mono Ioo_subset_Icc_self).congr_right hd.symm).congr ?_
    filter_upwards [hevent] with p hp
    exact (hderiv hp.1 hp.2.1).symm
  have hpersist := hlevel.eventually isOpen_Ioo hc
    ((hFp.sub hGp).mono Ioo_subset_Icc_self) hconv (v := fun _ => 0) tendsto_const_nhds
  filter_upwards [hpersist, hevent] with p hreg hp
  obtain ⟨x, hmono, hx⟩ := hreg.positive ha.le
  refine ⟨x, hmono.injective, fun i => ?_⟩
  obtain ⟨hi, hxi, heq, hne⟩ := hx i
  exact ⟨⟨hxi, sub_eq_zero.mp heq, _, (differentiableAt_of_deriv_ne_zero hne).hasDerivAt,
    hne⟩, hp.2.2 _ (Ioo_subset_Icc_self hi)⟩

end Periodic.Matches
