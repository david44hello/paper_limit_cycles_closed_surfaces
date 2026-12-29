-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.ProfileTail
public import Periodic.NodeLimit
public import Periodic.KernelJets
public import Periodic.Nodes
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

open KernelJets

namespace Shooting

/-- A finite list of nodes in one turn, with the weights fixing the local time scale. -/
structure Data (m L : ℕ) (g : ℝ → ℝ) where
  τ : Fin L → ℝ
  ε : Fin L → ℝ
  w : Fin L → ℝ
  Q : Fin L → Polynomial ℝ
  hm : 2 ≤ m
  hD : ∀ i j, i ≠ j → 0 < Profile.D τ j (τ i)
  hε : ∀ i, ε i ^ 2 = 1
  hw : ∀ i, 0 < w i
  hQ : ∀ i x, 0 ≤ (Q i).eval x
  hdeg : ∀ i, 2 ≤ (Q i).natDegree
  hmax : ∀ i, (Q i).natDegree ≤ m

variable {m L : ℕ} {g : ℝ → ℝ}
namespace Data
variable (D : Data m L g)

def H : Scalar := Profile.H m D.τ D.ε D.w D.Q

theorem H_pos {N : ℝ} (hN : 0 < N) (t : ℝ) : 0 < D.H N t :=
  Profile.H_pos D.hD D.hQ m D.ε D.w hN t

theorem trig_H (N : ℝ) : Trig (L*m) (D.H N) :=
  Profile.trig_H D.τ D.ε D.w N D.hm D.hmax

def speed (i : Fin L) : ℝ := D.ε i * D.w i

theorem speed_ne (i : Fin L) : D.speed i ≠ 0 :=
  mul_ne_zero (fun h => by simpa [h] using D.hε i) (D.hw i).ne'

def node (i : Fin L) (N s : ℝ) := D.τ i + D.speed i * s / N

theorem node_limit (i : Fin L) (s : ℝ) :
    Tendsto (fun N => D.node i N s) atTop (𝓝 (D.τ i)) := by
  simpa [node,div_eq_mul_inv] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (D.speed i * s) |>.const_add (D.τ i)

theorem local_limit (i : Fin L) (s : ℝ) :
    Tendsto (fun N => D.H N (D.node i N s)) atTop (𝓝 ((D.Q i).eval s)) :=
  NodeLimit.tendsto_H D.hm D.hD D.hmax D.hε D.hw i s

/-- On a full cell with one node, combine the local quadratic estimate
with the product lower bound on the compact part away from the node. -/
theorem cell_tail {K : Set ℝ} (hK : IsCompact K) (i : Fin L)
    (hsep : ∀ t ∈ K, ∀ j, t ≠ D.τ i → 0 < Profile.D D.τ j t) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℝ, 1 < N → ∀ s : ℝ, D.node i N s ∈ K →
      1/(1+D.H N (D.node i N s)) ≤ M/(1+s^2) := by
  obtain ⟨h,hh,C,hC,hnear⟩ := ProfileTail.uniform_tail D.hm D.hD D.hQ D.hdeg D.hε D.hw i
  let K' := K ∩ {t : ℝ | h ≤ |t-D.τ i|}
  have hk' : IsCompact K' := hK.inter_right (isClosed_le continuous_const (by fun_prop))
  have haway : ∀ t ∈ K', ∀ j, 0 < Profile.D D.τ j t := by
    intro t ht j
    apply hsep t ht.1 j
    intro he
    have hu : h ≤ |t-D.τ i| := ht.2
    rw [he, sub_self, abs_zero] at hu
    exact hh.not_ge hu
  obtain ⟨c,hc,hfar⟩ := ProfileTail.away_from_nodes D.hD D.hQ m D.ε D.w hk' haway
  obtain ⟨B,hB⟩ := hK.bddAbove_image
    (show ContinuousOn (fun t => ((t-D.τ i)/D.speed i)^2) K by fun_prop)
  refine ⟨max C ((1+B)/c),lt_of_lt_of_le hC (le_max_left ..),?_⟩
  intro N hN s hs
  by_cases hsmall : |D.ε i * D.w i * s / N| < h
  · exact (hnear N hN s hsmall).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  have hn : 0 < N := by linarith
  have hx : D.node i N s ∈ K' := by
    refine ⟨hs,?_⟩
    change h ≤ |D.τ i + D.speed i * s / N - D.τ i|
    rw [add_sub_cancel_left]
    exact le_of_not_gt hsmall
  have hbound : ((D.node i N s - D.τ i) / D.speed i)^2 ≤ B := hB ⟨_,hs,rfl⟩
  have heq : (D.node i N s - D.τ i) / D.speed i = s/N := by
    rw [node,add_sub_cancel_left]
    have := D.speed_ne i
    field_simp
  rw [heq,div_pow,div_le_iff₀ (by positivity)] at hbound
  have hB0 : 0 ≤ B := le_trans (sq_nonneg _) (show (s/N)^2 ≤ B by
    rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr hbound)
  have hlow : c*N^2 ≤ D.H N (D.node i N s) := hfar N _ hx
  have hpos := D.H_pos hn (D.node i N s)
  apply le_trans _ (div_le_div_of_nonneg_right (le_max_right C _) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hc]
  have haux : 1+s^2 ≤ (1+B)*N^2 := by nlinarith
  calc
    _ ≤ (1+B)*N^2*c := by rw [one_mul]; gcongr
    _ = (1+B)*(c*N^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Data
end Shooting

end Periodic
