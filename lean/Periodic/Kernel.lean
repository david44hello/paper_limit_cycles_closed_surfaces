-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.MeasurableSpace.Defs
@[expose] public section
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace Periodic

private lemma ratio_zh_le {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    (1 + h) / (z + h) ≤ 1 / a + 1 := by
  rw [add_div]
  have h1 : 1 / (z + h) ≤ 1 / a :=
    div_le_div_of_nonneg_left zero_le_one ha (by linarith)
  have h2 : h / (z + h) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  linarith

private lemma ratio_r_le {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) :
    (1 + h) / Real.sqrt (z + h ^ 2) ≤ 1 / Real.sqrt a + 1 := by
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs_le_r : Real.sqrt a ≤ Real.sqrt (z + h ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hh_le_r : h ≤ Real.sqrt (z + h ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hr_nonneg : 0 ≤ Real.sqrt (z + h ^ 2) := Real.sqrt_nonneg _
  rw [add_div]
  have h1 : 1 / Real.sqrt (z + h ^ 2) ≤ 1 / Real.sqrt a :=
    div_le_div_of_nonneg_left zero_le_one hs_pos hs_le_r
  have h2 : h / Real.sqrt (z + h ^ 2) ≤ 1 :=
    div_le_one_of_le₀ hh_le_r hr_nonneg
  linarith

private lemma bound1 {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    1 / (z + h) ≤ (1 / a + 1) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  rw [le_div_iff₀ h1h, one_div_mul_eq_div]
  exact ratio_zh_le ha haz hh

private lemma bound2 {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    1 / (z + h) ^ 2 ≤ ((1 / a) * (1 / a + 1)) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  rw [le_div_iff₀ h1h]
  calc 1 / (z + h) ^ 2 * (1 + h)
      = (1 * (1 + h)) / ((z + h) * (z + h)) := by rw [sq, div_mul_eq_mul_div]
    _ = (1 / (z + h)) * ((1 + h) / (z + h)) := by rw [div_mul_div_comm]
    _ ≤ (1 / a) * (1 / a + 1) :=
      mul_le_mul
        (div_le_div_of_nonneg_left zero_le_one ha (by linarith))
        (ratio_zh_le ha haz hh)
        (div_nonneg (by linarith) (by linarith))
        (div_nonneg zero_le_one ha.le)

private lemma bound3 {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    2 / (z + h) ^ 3 ≤ ((2 / a) * ((1 / a) * (1 / a + 1))) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  have h2_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have h1a_nonneg : 0 ≤ 1 / a := div_nonneg zero_le_one ha.le
  have h2a_nonneg : 0 ≤ 2 / a := div_nonneg h2_nonneg ha.le
  have h_zh_nonneg : 0 ≤ z + h := by linarith
  have h_1h_nonneg : 0 ≤ 1 + h := by linarith
  rw [le_div_iff₀ h1h]
  calc 2 / (z + h) ^ 3 * (1 + h)
      = (2 * (1 * (1 + h))) / ((z + h) * ((z + h) * (z + h))) := by
        rw [pow_three, div_mul_eq_mul_div, one_mul]
    _ = (2 / (z + h)) * ((1 / (z + h)) * ((1 + h) / (z + h))) := by
        rw [div_mul_div_comm, div_mul_div_comm]
    _ ≤ (2 / a) * ((1 / a) * (1 / a + 1)) :=
      mul_le_mul
        (div_le_div_of_nonneg_left h2_nonneg ha (by linarith))
        (mul_le_mul
          (div_le_div_of_nonneg_left zero_le_one ha (by linarith))
          (ratio_zh_le ha haz hh)
          (div_nonneg h_1h_nonneg h_zh_nonneg)
          h1a_nonneg)
        (mul_nonneg
          (div_nonneg zero_le_one h_zh_nonneg)
          (div_nonneg h_1h_nonneg h_zh_nonneg))
        h2a_nonneg

private lemma bound4 {a b z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hzb : z ≤ b) (hh : 0 ≤ h) :
    Real.sqrt (z + h ^ 2) - h ≤ (b * (1 / Real.sqrt a + 1)) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hr_pos : 0 < Real.sqrt (z + h ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hrh_pos : 0 < Real.sqrt (z + h ^ 2) + h := by linarith
  have hr_sq : Real.sqrt (z + h ^ 2) ^ 2 = z + h ^ 2 := Real.sq_sqrt (by linarith)
  have h_diff : (Real.sqrt (z + h ^ 2) - h) * (Real.sqrt (z + h ^ 2) + h) = z := by
    calc (Real.sqrt (z + h ^ 2) - h) * (Real.sqrt (z + h ^ 2) + h)
        = Real.sqrt (z + h ^ 2) ^ 2 - h ^ 2 := by ring
      _ = (z + h ^ 2) - h ^ 2 := by rw [hr_sq]
      _ = z := by ring
  have h_sub_eq : Real.sqrt (z + h ^ 2) - h = z / (Real.sqrt (z + h ^ 2) + h) :=
    eq_div_of_mul_eq (ne_of_gt hrh_pos) h_diff
  have h_rat : (1 + h) / (Real.sqrt (z + h ^ 2) + h) ≤ 1 / Real.sqrt a + 1 :=
    (div_le_div_of_nonneg_left (by linarith) hr_pos (by linarith)).trans (ratio_r_le ha haz)
  rw [le_div_iff₀ h1h, h_sub_eq, mul_comm_div]
  exact mul_le_mul hzb h_rat (div_nonneg h1h.le hrh_pos.le) (by linarith)

private lemma bound5 {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    1 / (2 * Real.sqrt (z + h ^ 2)) ≤ ((1 / 2) * (1 / Real.sqrt a + 1)) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  have h_half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [le_div_iff₀ h1h]
  calc 1 / (2 * Real.sqrt (z + h ^ 2)) * (1 + h)
      = (1 * (1 + h)) / (2 * Real.sqrt (z + h ^ 2)) := by rw [div_mul_eq_mul_div]
    _ = (1 / 2) * ((1 + h) / Real.sqrt (z + h ^ 2)) := by rw [div_mul_div_comm]
    _ ≤ (1 / 2) * (1 / Real.sqrt a + 1) :=
      mul_le_mul_of_nonneg_left (ratio_r_le ha haz) h_half_nonneg

private lemma bound6 {a z h : ℝ} (ha : 0 < a) (haz : a ≤ z) (hh : 0 ≤ h) :
    1 / (4 * Real.sqrt (z + h ^ 2) ^ 3) ≤
      ((1 / (4 * Real.sqrt a)) * ((1 / Real.sqrt a) * (1 / Real.sqrt a + 1))) / (1 + h) := by
  have h1h : 0 < 1 + h := by linarith
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hs_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs_le_r : Real.sqrt a ≤ Real.sqrt (z + h ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hr_nonneg : 0 ≤ Real.sqrt (z + h ^ 2) := Real.sqrt_nonneg _
  have h4s_pos : 0 < 4 * Real.sqrt a := by linarith
  have h1s_nonneg : 0 ≤ 1 / Real.sqrt a := div_nonneg zero_le_one hs_pos.le
  have h14s_nonneg : 0 ≤ 1 / (4 * Real.sqrt a) := div_nonneg zero_le_one h4s_pos.le
  rw [le_div_iff₀ h1h]
  calc 1 / (4 * Real.sqrt (z + h ^ 2) ^ 3) * (1 + h)
      = (1 * (1 * (1 + h))) / ((4 * Real.sqrt (z + h ^ 2)) *
          (Real.sqrt (z + h ^ 2) * Real.sqrt (z + h ^ 2))) := by
        simp only [pow_three, div_mul_eq_mul_div, one_mul, mul_assoc]
    _ = (1 / (4 * Real.sqrt (z + h ^ 2))) *
          ((1 / Real.sqrt (z + h ^ 2)) * ((1 + h) / Real.sqrt (z + h ^ 2))) := by
        rw [div_mul_div_comm, div_mul_div_comm]
    _ ≤ (1 / (4 * Real.sqrt a)) * ((1 / Real.sqrt a) * (1 / Real.sqrt a + 1)) :=
      mul_le_mul
        (div_le_div_of_nonneg_left zero_le_one h4s_pos (by linarith))
        (mul_le_mul
          (div_le_div_of_nonneg_left zero_le_one hs_pos hs_le_r)
          (ratio_r_le ha haz)
          (div_nonneg h1h.le hr_nonneg)
          h1s_nonneg)
        (mul_nonneg
          (div_nonneg zero_le_one hr_nonneg)
          (div_nonneg h1h.le hr_nonneg))
        h14s_nonneg

theorem kernelBound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Set.Icc a b, ∀ h : ℝ, 0 ≤ h →
    let r := Real.sqrt (z + h^2)
    1/(z+h) ≤ C/(1+h) ∧ 1/(z+h)^2 ≤ C/(1+h) ∧ 2/(z+h)^3 ≤ C/(1+h) ∧
    r-h ≤ C/(1+h) ∧ 1/(2*r) ≤ C/(1+h) ∧ 1/(4*r^3) ≤ C/(1+h) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hC1 : 0 < 1 / a + 1 := by positivity
  have hC2 : 0 < (1 / a) * (1 / a + 1) := by positivity
  have hC3 : 0 < (2 / a) * ((1 / a) * (1 / a + 1)) := by positivity
  have hC4 : 0 < b * (1 / Real.sqrt a + 1) := by positivity
  have hC5 : 0 < (1 / 2) * (1 / Real.sqrt a + 1) := by positivity
  have hC6 : 0 < (1 / (4 * Real.sqrt a)) * ((1 / Real.sqrt a) * (1 / Real.sqrt a + 1)) := by
    positivity
  refine ⟨(1 / a + 1) + (1 / a) * (1 / a + 1) + (2 / a) * ((1 / a) * (1 / a + 1)) +
      b * (1 / Real.sqrt a + 1) + (1 / 2) * (1 / Real.sqrt a + 1) +
      (1 / (4 * Real.sqrt a)) * ((1 / Real.sqrt a) * (1 / Real.sqrt a + 1)),
    by linarith, fun z hz h hh ↦ ?_⟩
  have haz : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  have h1h : 0 ≤ 1 + h := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (bound1 ha haz hh) (div_le_div_of_nonneg_right (by linarith) h1h)
  · exact le_trans (bound2 ha haz hh) (div_le_div_of_nonneg_right (by linarith) h1h)
  · exact le_trans (bound3 ha haz hh) (div_le_div_of_nonneg_right (by linarith) h1h)
  · exact le_trans (bound4 ha haz hzb hh) (div_le_div_of_nonneg_right (by linarith) h1h)
  · exact le_trans (bound5 ha haz hh) (div_le_div_of_nonneg_right (by linarith) h1h)
  · exact le_trans (bound6 ha haz hh) (div_le_div_of_nonneg_right (by linarith) h1h)

end Periodic
