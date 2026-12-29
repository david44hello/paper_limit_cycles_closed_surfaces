-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.ArcScale
public import Periodic.Cells
public import Periodic.Compose
public import Periodic.Matches
public import Periodic.Flow
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Shooting

def OnCompacts (P : ℝ → ℝ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ N in atTop, ∀ x ∈ Icc a b, P N x

/-- A flow between two cuts with initial-value derivative given by its
variational integral. Only positive paths on the entire arc qualify. -/
def Pass (V : Family) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : Scalar, Compose.Approx f F ∧ OnCompacts fun N x =>
    ∃ E : ℝ, ArcScale.Path (V N) a b x (F N x) E ∧ HasDerivAt (F N) (exp E) x

theorem Pass.comp {V : Family} {a b c : ℝ} {f g : ℝ → ℝ}
    (hf : Pass V a b f) (hg : Pass V b c g) (hb : b ∈ uIcc a c) :
    Pass V a c (g ∘ f) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun N => G N ∘ F N,hG.comp hF,?_⟩
  intro l r hl hlr
  filter_upwards [hf l r hl hlr,hF.through hg l r hl hlr] with N hN hgN x hx
  obtain ⟨E,hp,hd⟩ := hN x hx
  obtain ⟨E',hp',hd'⟩ := hgN x hx
  exact ⟨E+E',hp.glue hp' hb,by rw [Real.exp_add,mul_comm]; exact hd'.comp x hd⟩

def Cell {m L : ℕ} {g : ℝ → ℝ} (D : Data m L g) (i : Fin L) (a b : ℝ) : Prop :=
  0 < (D.τ i - a) / D.speed i ∧ 0 < (b - D.τ i) / D.speed i ∧
    ∀ t ∈ uIcc a b, ∀ j, t ≠ D.τ i → 0 < Profile.D D.τ j t

/-- A common end point of two oriented flows, with an unequal derivative. -/
theorem matching {V : Family} {a b e : ℝ} (ha : a < e) (hb : e < b)
    {f g : ℝ → ℝ} {n : ℕ} (hf : Pass V a e f) (hg : Pass V b e g)
    (h : Many (Cross f g) n) :
    ∀ᶠ N in atTop, Many (fun x => ∃ E, ArcScale.Path (V N) a b x x E ∧ E ≠ 0) n := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  let P : ℝ → ℝ → Prop := fun N x =>
    (∃ E, ArcScale.Path (V N) a e x (F N x) E ∧ HasDerivAt (F N) (exp E) x) ∧
    ∃ E, ArcScale.Path (V N) b e x (G N x) E ∧ HasDerivAt (G N) (exp E) x
  have hev := Matches.eventually_many_cross (Fp := F) (Gp := G) (P := P)
    h hF.diff hG.diff hF.cont hG.cont (fun l r hl hlr => by
      refine ⟨?_,hF.val l r hl hlr,hG.val l r hl hlr,hF.der l r hl hlr,hG.der l r hl hlr⟩
      filter_upwards [hF.localDiff l r hl hlr,hG.localDiff l r hl hlr,
        hf l r hl hlr,hg l r hl hlr] with N hd hd' hp hp'
      exact ⟨hd,hd',fun x hx => ⟨hp x hx,hp' x hx⟩⟩)
  filter_upwards [hev] with N hN
  obtain ⟨x,hx,hx'⟩ := hN
  refine ⟨x,hx,fun i => ?_⟩
  obtain ⟨⟨_,hm,s,hs,hne⟩,⟨E,hp,hd⟩,⟨E',hp',hd'⟩⟩ := hx' i
  rw [← hm] at hp'
  have he : e ∈ uIcc a b := by rw [uIcc_of_le (ha.trans hb).le]; exact ⟨ha.le,hb.le⟩
  refine ⟨_, hp.glue hp'.reverse he, fun hz => hne ?_⟩
  rw [hs.unique (hd.sub hd'), show E = E' by linarith, sub_self]

end Shooting

end Periodic
