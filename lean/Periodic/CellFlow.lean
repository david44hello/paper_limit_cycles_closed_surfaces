-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Periodic.Joint
public import Periodic.Transport
public import Periodic.Kernel
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Periodic

namespace Shooting
open KernelJets

def kernelField (K : Kernel) (c h : ℝ → ℝ) : Scalar :=
  fun s z => c s * K.eval z (h s)

theorem jet_formula (K : Kernel) (c h : ℝ → ℝ) (j : Fin 3) (s : ℝ)
    {z : ℝ} (hz : 0 < z) (hh : 0 ≤ h s) :
    stateJet (kernelField K c h) j s z = c s * jet j K z (h s) := by
  rw [jet_eq_iteratedDeriv j K hz hh]
  exact iteratedDeriv_const_smul_field (x := z) (n := j.val) (c s) (fun w => K.eval w (h s))

theorem regular_kernel (K : Kernel) {c h : ℝ → ℝ} (hc : Continuous c)
    (hh : Continuous h) (hp : ∀ s, 0 ≤ h s) : Regular (kernelField K c h) := by
  constructor
  · intro s z hz
    have hz' : 0 < z := hz
    have hh' := hp s
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ 2 (fun z => c s * K.eval z (h s)) z
    cases K <;> simp only [Kernel.eval] <;> fun_prop (disch := positivity)
  intro j
  have hcont : ContinuousOn (fun p : Plane => c p.1 * jet j K p.2 (h p.1)) (univ ×ˢ Ioi 0) :=
    (hc.comp continuous_fst).continuousOn.mul
      ((continuousOn_jet j K).comp (f := fun p : Plane => (p.2,h p.1)) (by fun_prop)
        (fun p hp' => ⟨hp'.2,hp _⟩))
  exact hcont.congr fun p hmem => jet_formula K c h j p.1 hmem.2 (hp _)

namespace Data
variable {m L : ℕ} {g : ℝ → ℝ} (D : Data m L g) (K : Kernel) (i : Fin L)

def V (N : ℝ) := Transport.field K g (D.H N) N

def coeff (N s : ℝ) : ℝ := -D.speed i * g (D.node i N s)

def localField (N : ℝ) :=
  kernelField K (D.coeff i N) (fun s => D.H N (D.node i N s))

def limitField :=
  kernelField K (fun _ => -D.speed i * g (D.τ i)) (fun s => (D.Q i).eval s)

theorem regular_local (hg : Continuous g) {N : ℝ} (hN : 0 < N) :
    Regular (D.localField K i N) := by
  have ht : Continuous (D.node i N) := by unfold node; fun_prop
  exact regular_kernel K (continuous_const.mul (hg.comp ht))
    ((Profile.trig_contDiff (D.trig_H N)).continuous.comp ht) (fun _ => (D.H_pos hN _).le)

theorem regular_limit : Regular (D.limitField K i) :=
  regular_kernel K continuous_const (D.Q i).continuous (D.hQ i)

theorem jet_limit (hg : Continuous g) (s : ℝ) (z : ℝ) (hz : 0 < z) (j : Fin 3) :
    Tendsto (fun N => stateJet (D.localField K i N) j s z) atTop
      (𝓝 (stateJet (D.limitField K i) j s z)) := by
  have hc := (hg.continuousAt.tendsto.comp (D.node_limit i s)).const_mul (-D.speed i)
  have hj := (continuousAt_jet j K hz (D.hQ i s)).tendsto.comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (D.local_limit i s))
  rw [limitField, jet_formula K _ _ j s hz (D.hQ i s)]
  refine (hc.mul hj).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (jet_formula K (D.coeff i N) (fun t => D.H N (D.node i N t)) j s hz (D.H_pos hN (D.node i N s)).le).symm

def endpoint (a N : ℝ) := (a - D.τ i) / D.speed i * N

theorem node_endpoint (a : ℝ) {N : ℝ} (hn : N ≠ 0) :
    D.node i N (D.endpoint i a N) = a := by
  unfold node endpoint
  have := D.speed_ne i
  field_simp
  ring

theorem left_limit {a b : ℝ} (hc : Cell D i a b) :
    Tendsto (D.endpoint i a) atTop atBot := by
  have hneg : (a - D.τ i) / D.speed i < 0 := by
    rw [← neg_sub (D.τ i) a, neg_div]; exact neg_neg_of_pos hc.1
  exact tendsto_id.const_mul_atTop_of_neg hneg

theorem right_limit {a b : ℝ} (hc : Cell D i a b) :
    Tendsto (D.endpoint i b) atTop atTop :=
  tendsto_id.const_mul_atTop hc.2.1

theorem node_inside {a b s N : ℝ} (hN : 0 < N)
    (hs : s ∈ Icc (D.endpoint i a N) (D.endpoint i b N)) : D.node i N s ∈ uIcc a b := by
  have hn (r) : ArcScale.nodeTime (D.τ i) (D.speed i / N) r = D.node i N r := by
    unfold ArcScale.nodeTime node
    ring
  have hmem := mem_image_of_mem (ArcScale.nodeTime (D.τ i) (D.speed i / N))
    (Icc_subset_uIcc hs)
  rw [ArcScale.nodeTime_image, hn, hn, hn, D.node_endpoint i a hN.ne',
    D.node_endpoint i b hN.ne'] at hmem
  exact hmem

theorem bounds (hg : Continuous g) {a b : ℝ} (hc : Cell D i a b) :
    BoundedJets (D.localField K i) (D.endpoint i a) (D.endpoint i b) := by
  intro l r hl hlr
  obtain ⟨B,hB⟩ := isCompact_uIcc.bddAbove_image
    (show ContinuousOn (fun t => |-D.speed i * g t|) (uIcc a b) by fun_prop)
  obtain ⟨M,hM,hm⟩ := D.cell_tail isCompact_uIcc i hc.2.2
  obtain ⟨C,hC,hc'⟩ := exists_jet_bound (@kernelBound) hl hlr
  refine ⟨(|B|+1)*C*M,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN s hs z hz j
  have hn := zero_lt_one.trans hN
  have hmem := D.node_inside i hn hs
  have hb : |D.coeff i N s| ≤ |B|+1 := le_trans (hB ⟨_,hmem,rfl⟩) (by linarith [le_abs_self B])
  rw [localField,jet_formula K _ (fun t => D.H N (D.node i N t)) j s (hl.trans_le hz.1) (D.H_pos hn _).le, abs_mul]
  have low := D.H_pos hn (D.node i N s)
  calc
    _ ≤ (|B|+1) * (C / (1 + D.H N (D.node i N s))) :=
      mul_le_mul hb (hc' K j z hz _ low.le) (abs_nonneg _) (by positivity)
    _ = (|B|+1)*C*(1/(1+D.H N (D.node i N s))) := by ring
    _ ≤ (|B|+1)*C*(M/(1+s^2)) := mul_le_mul_of_nonneg_left (hm N hN s hmem) (by positivity)
    _ = _ := by ring

theorem scaled_field {N : ℝ} (hn : N ≠ 0) :
    D.localField K i N = ArcScale.scaled (D.V K N) (D.τ i) (D.speed i / N) := by
  funext s z
  unfold localField kernelField coeff ArcScale.scaled ArcScale.nodeTime V Transport.field node
  rw [div_mul_eq_mul_div]
  field_simp

theorem pass_cell (variation : Stability.FirstVariation) (hg : Continuous g) {a b : ℝ}
    (hc : Cell D i a b) {p : Letter} (hv : p.Valid K m) (hQ : D.Q i = p.Q)
    (ha : -D.speed i * g (D.τ i) = p.a) : Pass (D.V K) a b p.step := by
  have hreg := (eventually_gt_atTop (0:ℝ)).mono fun N hN => D.regular_local K i hg hN
  have hpath : FromInfinity (D.limitField K i) p.step := by
    unfold limitField kernelField
    rw [ha,hQ]
    exact hv.2.2.2.2.2
  have hb := D.bounds K i hg hc
  have hdom := limit_bounds (D.left_limit i hc) (D.right_limit i hc) hb (D.jet_limit K i hg)
  obtain ⟨F,hF,hp⟩ := joint_dependence variation (D.left_limit i hc) (D.right_limit i hc) hreg
    (D.regular_limit K i) hb hdom (D.jet_limit K i hg) hpath
  refine ⟨F,hF,?_⟩
  intro x y hx hxy
  filter_upwards [hp x y hx hxy, eventually_gt_atTop (0:ℝ)] with N hN hn z hz
  obtain ⟨E,hp',hd⟩ := hN z hz
  refine ⟨E,?_,hd⟩
  rw [D.scaled_field K i hn.ne'] at hp'
  have hev := (ArcScale.path_scaled_iff (div_ne_zero (D.speed_ne i) hn.ne')).mp hp'
  have htime (t) : ArcScale.nodeTime (D.τ i) (D.speed i / N) (D.endpoint i t N) = t := by
    unfold ArcScale.nodeTime
    rw [div_mul_eq_mul_div]
    exact D.node_endpoint i t hn.ne'
  rwa [htime,htime] at hev

end Data
end Shooting

end Periodic
