/- GID: D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2
   generality: I
   mirror-B: D5/B/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.claim; result=D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result; claim=D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.claim
   digest: A six-clock extreme-value copula refutes the upper bound in conjecture C2. -/

import D5.S3.Analytic.Probability.ExtremeValueCopula.CopulaLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- The one-variable substitutions in PickandsSpearman are adapted from Marcus
Rockel's Copula/ExtremeValue/PickandsSpearman.lean in Corrram/copula,
commit fe53ea2f3e6af41da8541e7d0aa2edc38ed0dcc8. Copyright (c) 2026 Marcus Rockel.
The adapted code is distributed under Apache-2.0. -/

section

open Set MeasureTheory

namespace C2Probe

/-- Integral of the reciprocal square of a positive affine function on an interval. -/
private theorem integral_affine_inv_sq {p q m c : ℝ}
    (hp : 0 < m * p + c) (hq : 0 < m * q + c) :
    (∫ s in p..q, ((m * s + c) ^ 2)⁻¹) =
      (q - p) / ((m * p + c) * (m * q + c)) := by
  by_cases hm : m = 0
  · subst m
    simp only [zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
    rw [pow_two, div_eq_mul_inv]
  · have hz : (0 : ℝ) ∉ Set.uIcc (m * p + c) (m * q + c) := by
      rw [uIcc]
      exact fun h => (lt_min hp hq).not_ge h.1
    have hint := integral_zpow (a := m * p + c) (b := m * q + c) (n := -2)
      (Or.inr ⟨by decide, hz⟩)
    have heval :
        (∫ x in (m * p + c)..(m * q + c), (x ^ 2)⁻¹) =
          (m * p + c)⁻¹ - (m * q + c)⁻¹ := by
      convert hint using 1 <;> norm_num [zpow_neg, sub_eq_add_neg, add_comm]
      ring
    calc
      _ = m⁻¹ * (∫ x in (m * p + c)..(m * q + c), (x ^ 2)⁻¹) :=
        intervalIntegral.integral_comp_mul_add (f := fun x : ℝ => (x ^ 2)⁻¹) hm c
      _ = _ := by
        rw [heval]
        field_simp
        ring

/-- The preregistered spectral function, with `s` on the first coordinate. -/
noncomputable def pickands (s : ℝ) : ℝ :=
  max (119 / 150 * s) (1 / 150 * (1 - s)) +
  max (58 / 375 * s) (2 / 375 * (1 - s)) +
  max (4 / 125 * s) (1 / 125 * (1 - s)) +
  max (1 / 125 * s) (4 / 125 * (1 - s)) +
  max (2 / 375 * s) (58 / 375 * (1 - s)) +
  max (1 / 150 * s) (119 / 150 * (1 - s))

private theorem pickands_continuous : Continuous pickands := by
  unfold pickands
  fun_prop

private theorem pickands_symm (s : ℝ) : pickands (1 - s) = pickands s := by
  unfold pickands
  rw [show 1 - (1 - s) = s by ring]
  rw [max_comm (119 / 150 * (1 - s)), max_comm (58 / 375 * (1 - s)),
    max_comm (4 / 125 * (1 - s)), max_comm (1 / 125 * (1 - s)),
    max_comm (2 / 375 * (1 - s)), max_comm (1 / 150 * (1 - s))]
  ring

private theorem pickands_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    max s (1 - s) ≤ pickands s ∧ pickands s ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  unfold pickands
  have h1 : max (119 / 150 * s) (1 / 150 * (1 - s)) ≤
      (119 / 150 * s) + (1 / 150 * (1 - s)) := by
    apply max_le <;> linarith
  have h2 : max (58 / 375 * s) (2 / 375 * (1 - s)) ≤
      (58 / 375 * s) + (2 / 375 * (1 - s)) := by
    apply max_le <;> linarith
  have h3 : max (4 / 125 * s) (1 / 125 * (1 - s)) ≤
      (4 / 125 * s) + (1 / 125 * (1 - s)) := by
    apply max_le <;> linarith
  have h4 : max (1 / 125 * s) (4 / 125 * (1 - s)) ≤
      (1 / 125 * s) + (4 / 125 * (1 - s)) := by
    apply max_le <;> linarith
  have h5 : max (2 / 375 * s) (58 / 375 * (1 - s)) ≤
      (2 / 375 * s) + (58 / 375 * (1 - s)) := by
    apply max_le <;> linarith
  have h6 : max (1 / 150 * s) (119 / 150 * (1 - s)) ≤
      (1 / 150 * s) + (119 / 150 * (1 - s)) := by
    apply max_le <;> linarith
  refine ⟨max_le ?_ ?_, ?_⟩
  · linarith [le_max_left (119 / 150 * s) (1 / 150 * (1 - s)),
      le_max_left (58 / 375 * s) (2 / 375 * (1 - s)),
      le_max_left (4 / 125 * s) (1 / 125 * (1 - s)),
      le_max_left (1 / 125 * s) (4 / 125 * (1 - s)),
      le_max_left (2 / 375 * s) (58 / 375 * (1 - s)),
      le_max_left (1 / 150 * s) (119 / 150 * (1 - s))]
  · linarith [le_max_right (119 / 150 * s) (1 / 150 * (1 - s)),
      le_max_right (58 / 375 * s) (2 / 375 * (1 - s)),
      le_max_right (4 / 125 * s) (1 / 125 * (1 - s)),
      le_max_right (1 / 125 * s) (4 / 125 * (1 - s)),
      le_max_right (2 / 375 * s) (58 / 375 * (1 - s)),
      le_max_right (1 / 150 * s) (119 / 150 * (1 - s))]
  · linarith [h1,
      h2,
      h3,
      h4,
      h5,
      h6]

private theorem segment1 {s : ℝ} (hs : s ∈ Icc (0) (1 / 120)) :
    1 + pickands s = (-1) * s + (2) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_right (show (119 / 150 * s) ≤ (1 / 150 * (1 - s)) by linarith),
    max_eq_right (show (58 / 375 * s) ≤ (2 / 375 * (1 - s)) by linarith),
    max_eq_right (show (4 / 125 * s) ≤ (1 / 125 * (1 - s)) by linarith),
    max_eq_right (show (1 / 125 * s) ≤ (4 / 125 * (1 - s)) by linarith),
    max_eq_right (show (2 / 375 * s) ≤ (58 / 375 * (1 - s)) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment2 {s : ℝ} (hs : s ∈ Icc (1 / 120) (1 / 30)) :
    1 + pickands s = (-1 / 5) * s + (299 / 150) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_right (show (58 / 375 * s) ≤ (2 / 375 * (1 - s)) by linarith),
    max_eq_right (show (4 / 125 * s) ≤ (1 / 125 * (1 - s)) by linarith),
    max_eq_right (show (1 / 125 * s) ≤ (4 / 125 * (1 - s)) by linarith),
    max_eq_right (show (2 / 375 * s) ≤ (58 / 375 * (1 - s)) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment3 {s : ℝ} (hs : s ∈ Icc (1 / 30) (1 / 5)) :
    1 + pickands s = (-1 / 25) * s + (497 / 250) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_left (show (2 / 375 * (1 - s)) ≤ (58 / 375 * s) by linarith),
    max_eq_right (show (4 / 125 * s) ≤ (1 / 125 * (1 - s)) by linarith),
    max_eq_right (show (1 / 125 * s) ≤ (4 / 125 * (1 - s)) by linarith),
    max_eq_right (show (2 / 375 * s) ≤ (58 / 375 * (1 - s)) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment4 {s : ℝ} (hs : s ∈ Icc (1 / 5) (4 / 5)) :
    1 + pickands s = (0) * s + (99 / 50) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_left (show (2 / 375 * (1 - s)) ≤ (58 / 375 * s) by linarith),
    max_eq_left (show (1 / 125 * (1 - s)) ≤ (4 / 125 * s) by linarith),
    max_eq_right (show (1 / 125 * s) ≤ (4 / 125 * (1 - s)) by linarith),
    max_eq_right (show (2 / 375 * s) ≤ (58 / 375 * (1 - s)) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment5 {s : ℝ} (hs : s ∈ Icc (4 / 5) (29 / 30)) :
    1 + pickands s = (1 / 25) * s + (487 / 250) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_left (show (2 / 375 * (1 - s)) ≤ (58 / 375 * s) by linarith),
    max_eq_left (show (1 / 125 * (1 - s)) ≤ (4 / 125 * s) by linarith),
    max_eq_left (show (4 / 125 * (1 - s)) ≤ (1 / 125 * s) by linarith),
    max_eq_right (show (2 / 375 * s) ≤ (58 / 375 * (1 - s)) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment6 {s : ℝ} (hs : s ∈ Icc (29 / 30) (119 / 120)) :
    1 + pickands s = (1 / 5) * s + (269 / 150) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_left (show (2 / 375 * (1 - s)) ≤ (58 / 375 * s) by linarith),
    max_eq_left (show (1 / 125 * (1 - s)) ≤ (4 / 125 * s) by linarith),
    max_eq_left (show (4 / 125 * (1 - s)) ≤ (1 / 125 * s) by linarith),
    max_eq_left (show (58 / 375 * (1 - s)) ≤ (2 / 375 * s) by linarith),
    max_eq_right (show (1 / 150 * s) ≤ (119 / 150 * (1 - s)) by linarith)]
  ring

private theorem segment7 {s : ℝ} (hs : s ∈ Icc (119 / 120) (1)) :
    1 + pickands s = (1) * s + (1) := by
  obtain ⟨hleft, hright⟩ := hs
  unfold pickands
  rw [max_eq_left (show (1 / 150 * (1 - s)) ≤ (119 / 150 * s) by linarith),
    max_eq_left (show (2 / 375 * (1 - s)) ≤ (58 / 375 * s) by linarith),
    max_eq_left (show (1 / 125 * (1 - s)) ≤ (4 / 125 * s) by linarith),
    max_eq_left (show (4 / 125 * (1 - s)) ≤ (1 / 125 * s) by linarith),
    max_eq_left (show (58 / 375 * (1 - s)) ≤ (2 / 375 * s) by linarith),
    max_eq_left (show (119 / 150 * (1 - s)) ≤ (1 / 150 * s) by linarith)]
  ring

private noncomputable def integrand (s : ℝ) : ℝ := ((1 + pickands s) ^ 2)⁻¹

private theorem integrate_segment {p q m c : ℝ} (hpq : p ≤ q)
    (h : ∀ s ∈ Icc p q, 1 + pickands s = m * s + c)
    (hp : 0 < m * p + c) (hq : 0 < m * q + c) :
    (∫ s in p..q, integrand s) = (q - p) / ((m * p + c) * (m * q + c)) := by
  rw [← integral_affine_inv_sq hp hq]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hpq]
  intro s hs
  simp only [integrand, h s hs]

private theorem integrable_segment {p q : ℝ} (hpq : p ≤ q) (hp : 0 ≤ p) (hq : q ≤ 1) :
    IntervalIntegrable integrand volume p q := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hpq]
  apply ContinuousOn.inv₀
  · exact ((continuous_const.add pickands_continuous).pow 2).continuousOn
  · intro s hs
    have hb := (pickands_bounds ⟨le_trans hp hs.1, le_trans hs.2 hq⟩).1
    have hn := (le_max_left s (1 - s)).trans hb
    exact pow_ne_zero 2 (show 1 + pickands s ≠ 0 by linarith [le_trans hp hs.1])

/-- The actual interval integral in the Pickands formula for the Spearman coefficient. -/
private theorem pickands_spearman_integral :
    (12 * (∫ s in (0 : ℝ)..1, ((1 + pickands s) ^ 2)⁻¹) - 3) =
      2143595 / 38780379 := by
  change 12 * (∫ s in (0 : ℝ)..1, integrand s) - 3 = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 0) (q := 1 / 120) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 1 / 120) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 1 / 120) (q := 1 / 30) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 1 / 30) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 1 / 30) (q := 1 / 5) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 1 / 5) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 1 / 5) (q := 4 / 5) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 4 / 5) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 4 / 5) (q := 29 / 30) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 29 / 30) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable_segment (p := 29 / 30) (q := 119 / 120) (by norm_num) (by norm_num) (by norm_num))
    (integrable_segment (p := 119 / 120) (q := 1) (by norm_num) (by norm_num) (by norm_num))]
  rw [integrate_segment (by norm_num) (fun s hs => segment1 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment2 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment3 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment4 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment5 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment6 hs) (by norm_num) (by norm_num)]
  rw [integrate_segment (by norm_num) (fun s hs => segment7 hs) (by norm_num) (by norm_num)]
  norm_num

end C2Probe

end

section

namespace C2Kendall

noncomputable def aSix : Fin 6 → ℝ :=
  ![119 / 150, 58 / 375, 4 / 125, 1 / 125, 2 / 375, 1 / 150]

noncomputable def bSix : Fin 6 → ℝ :=
  ![1 / 150, 2 / 375, 1 / 125, 4 / 125, 58 / 375, 119 / 150]

private theorem aSix_pos (i : Fin 6) : 0 < aSix i := by
  fin_cases i <;> norm_num [aSix]

private theorem bSix_pos (i : Fin 6) : 0 < bSix i := by
  fin_cases i <;> norm_num [bSix]

private theorem aSix_sum : ∑ i, aSix i = 1 := by
  norm_num [Fin.sum_univ_succ, aSix]

private theorem bSix_sum : ∑ i, bSix i = 1 := by
  norm_num [Fin.sum_univ_succ, bSix]

private theorem six_commonWinner_sum :
    (∑ i, (clockLaw 6 (commonWinner aSix bSix i)).toReal) = 334 / 9065 := by
  have h (i : Fin 6) : 0 ≤ 1 / (1 + ∑ j : Fin 5,
      max (aSix (i.succAbove j) / aSix i) (bSix (i.succAbove j) / bSix i)) := by
    have hs : 0 ≤ ∑ j : Fin 5,
        max (aSix (i.succAbove j) / aSix i) (bSix (i.succAbove j) / bSix i) :=
      Finset.sum_nonneg fun j _ ↦ (div_pos (aSix_pos _) (aSix_pos _)).le.trans (le_max_left _ _)
    positivity
  simp_rw [commonWinner_formula aSix bSix aSix_pos bSix_pos, ENNReal.toReal_ofReal (h _)]
  norm_num [Fin.sum_univ_succ, Fin.succAbove, aSix, bSix, max_def]

private theorem six_kendallClock : kendallClock aSix bSix = 334 / 9065 := by
  rw [kendallClock_eq_sum aSix bSix aSix_pos bSix_pos, six_commonWinner_sum]

private theorem six_kendallTau : kendallTau (copulaLaw aSix bSix) = 334 / 9065 :=
  (kendallTau_eq_clock aSix bSix aSix_pos bSix_pos).trans six_kendallClock

end C2Kendall

open MeasureTheory Set
open scoped ENNReal

namespace C2Kendall
namespace PickandsSpearman

variable {A : ℝ → ℝ}

private theorem exp_lt_one_of_neg {z : ℝ} (hz : z < 0) : Real.exp z < 1 := by
  simpa using Real.exp_lt_exp.2 hz

open Classical in
/-- `A` on `(0,1)`, extended by `1`: a measurable version of a Pickands function. -/
noncomputable def extend (A : ℝ → ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise A (fun _ => 1)

private theorem extend_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : extend A t = A t :=
  Set.piecewise_eq_of_mem _ _ _ ht

private theorem measurable_extend (hA : Continuous A) : Measurable (extend A) :=
  hA.measurable.piecewise measurableSet_Ioo measurable_const

private theorem extend_pos (hA : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < A t) (t : ℝ) : 0 < extend A t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [extend_eq ht]
    exact hA t ht
  · rw [extend, Set.piecewise_eq_of_notMem _ _ _ ht]
    norm_num

/-- The Pickands CDF on `(0,1)²` as a function of two real variables. -/
noncomputable def kernel (A : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (Real.log (x * y) * extend A (Real.log y / Real.log (x * y)))

/-- The integrand after the substitution `x = y^{1/t - 1}`. -/
noncomputable def kernelT (A : ℝ → ℝ) (t y : ℝ) : ℝ :=
  -Real.log y * ((t⁻¹) ^ 2 * Real.exp (Real.log y * ((extend A t + 1) * t⁻¹ - 1)))

private theorem measurable_kernelT (hA : Continuous A) :
    Measurable (fun p : ℝ × ℝ => kernelT A p.2 p.1) := by
  have he := measurable_extend hA
  unfold kernelT
  fun_prop

private theorem kernelT_nonneg {t y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ kernelT A t y := by
  unfold kernelT
  have : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy.1.le hy.2.le)
  positivity

/-- The substitution map `t ↦ y ^ (1/t - 1) = exp(log y (1/t - 1))` of `(0,1)` onto itself. -/
noncomputable def substMap (y t : ℝ) : ℝ := Real.exp (Real.log y * (t⁻¹ - 1))

/-- The Jacobian `|d/dt substMap y t| = (-log y) t⁻² substMap y t`. -/
noncomputable def substJac (y t : ℝ) : ℝ := -Real.log y * ((t⁻¹) ^ 2 * substMap y t)

private theorem substMap_pos (y t : ℝ) : 0 < substMap y t := Real.exp_pos _

private theorem substJac_nonneg {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (t : ℝ) : 0 ≤ substJac y t := by
  have : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy.1.le hy.2.le)
  have := substMap_pos y t
  unfold substJac
  positivity

/-- The substitution `x = y ^ (1/t - 1)` for lower integrals over `(0,1)`. -/
private theorem lintegral_subst {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (0 : ℝ) 1, g x =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (substJac y t) * g (substMap y t) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hL0 : Real.log y < 0 := Real.log_neg hy0 hy1
  have hLne : Real.log y ≠ 0 := hL0.ne
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (substMap y)
      (substMap y t * (Real.log y * (-(t ^ 2)⁻¹))) (Ioo 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log y * (t⁻¹ - 1)) (Real.log y * (-(t ^ 2)⁻¹)) t :=
      ((hasDerivAt_inv ht.1.ne').sub_const 1).const_mul (Real.log y)
    exact h1.exp.hasDerivWithinAt
  have hinj : InjOn (substMap y) (Ioo 0 1) := by
    intro a _ b _ hab
    have h := Real.exp_injective hab
    have h2 : a⁻¹ = b⁻¹ := by
      have := mul_left_cancel₀ hLne h
      linarith
    exact inv_injective h2
  have himg : substMap y '' Ioo 0 1 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨substMap_pos _ _, exp_lt_one_of_neg ?_⟩
      have : 1 < t⁻¹ := (one_lt_inv₀ ht.1).2 ht.2
      nlinarith
    · rintro ⟨hx0, hx1⟩
      have hlx : Real.log x < 0 := Real.log_neg hx0 hx1
      have hden : Real.log x + Real.log y < 0 := by linarith
      refine ⟨Real.log y / (Real.log x + Real.log y),
        ⟨div_pos_of_neg_of_neg hL0 hden, (div_lt_one_of_neg hden).2 (by linarith)⟩, ?_⟩
      rw [substMap, inv_div, div_sub_one hLne, mul_div_cancel₀ _ hLne, add_sub_cancel_right,
        Real.exp_log hx0]
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj g
  rw [himg] at key
  rw [key]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hpos : 0 < substMap y t * (Real.log y * (-(t ^ 2)⁻¹)) :=
    mul_pos (substMap_pos _ _)
      (mul_pos_of_neg_of_neg hL0 (neg_neg_of_pos (inv_pos.2 (pow_pos ht.1 2))))
  simp only
  rw [abs_of_pos hpos, substJac, inv_pow]
  congr 2
  ring

private theorem log_substMap_mul {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.log (substMap y t * y) = Real.log y * t⁻¹ := by
  rw [Real.log_mul (substMap_pos y t).ne' hy.1.ne', substMap, Real.log_exp]
  ring

private theorem ratio_substMap {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.log y / Real.log (substMap y t * y) = t := by
  have hLne : Real.log y ≠ 0 := (Real.log_neg hy.1 hy.2).ne
  rw [log_substMap_mul hy]
  field_simp

/-- The Gamma integral `∫₀¹ (-log y) y^{b-1} dy = 1 / b²` for `b > 0`. -/
private theorem lintegral_gamma {b : ℝ} (hb0 : 0 < b) :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-Real.log y * Real.exp (Real.log y * (b - 1))) =
      ENNReal.ofReal (1 / b ^ 2) := by
  have hbinv : 0 < b⁻¹ := inv_pos.2 hb0
  have himg : (fun s : ℝ => Real.exp (-(s * b⁻¹))) '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, exp_lt_one_of_neg (neg_neg_of_pos (mul_pos hs hbinv))⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨-Real.log y * b, mul_pos (neg_pos.2 (Real.log_neg hy0 hy1)) hb0, ?_⟩
      simp only
      rw [mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one, neg_neg, Real.exp_log hy0]
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => Real.exp (-(s * b⁻¹)))
      (Real.exp (-(s * b⁻¹)) * -(1 * b⁻¹)) (Ioi 0) s := by
    intro s _
    exact (((hasDerivAt_id s).mul_const b⁻¹).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ => Real.exp (-(s * b⁻¹))) (Ioi 0) := by
    intro a _ c _ h
    have h' := Real.exp_injective h
    have : a * b⁻¹ = c * b⁻¹ := by linarith
    exact mul_right_cancel₀ hbinv.ne' this
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun y => ENNReal.ofReal (-Real.log y * Real.exp (Real.log y * (b - 1))))
  rw [himg] at key
  rw [key]
  have hpt : EqOn (fun s => ENNReal.ofReal |Real.exp (-(s * b⁻¹)) * -(1 * b⁻¹)| *
      ENNReal.ofReal (-Real.log (Real.exp (-(s * b⁻¹))) *
        Real.exp (Real.log (Real.exp (-(s * b⁻¹))) * (b - 1))))
      (fun s => ENNReal.ofReal ((b⁻¹) ^ 2 * (Real.exp (-s) * s))) (Ioi 0) := by
    intro s _
    simp only
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [abs_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)), Real.log_exp]
    have : Real.exp (-(s * b⁻¹)) * Real.exp (-(s * b⁻¹) * (b - 1)) = Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [← this]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) := by
    refine (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hint : IntegrableOn (fun s : ℝ => (b⁻¹) ^ 2 * (Real.exp (-s) * s)) (Ioi 0) :=
    h1.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul]
    have hg := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)
    have h2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, h2] at hg
    rw [← hg, mul_one, inv_pow, one_div]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    have : (0 : ℝ) < s := hs
    positivity

/-- The inner substitution `x = exp(log y (1/t - 1))` for the Pickands CDF. -/
private theorem lintegral_kernel {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (kernel A x y) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (kernelT A t y) := by
  rw [lintegral_subst hy]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  simp only
  rw [← ENNReal.ofReal_mul (substJac_nonneg hy t)]
  congr 1
  rw [kernel, ratio_substMap hy t, log_substMap_mul hy, kernelT, substJac, substMap]
  have hexp : Real.exp (Real.log y * (t⁻¹ - 1)) * Real.exp (Real.log y * t⁻¹ * extend A t) =
      Real.exp (Real.log y * ((extend A t + 1) * t⁻¹ - 1)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [← hexp]
  ring

/-- The inner Gamma integral `∫₀¹ (-log y) y^{b-1} dy · t⁻² = (A(t) + 1)⁻²`. -/
private theorem lintegral_kernelT (hA : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < A t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (kernelT A t y) =
      ENNReal.ofReal (1 / (extend A t + 1) ^ 2) := by
  have hE := extend_pos hA t
  have ht0 := ht.1
  have hb0 : 0 < (extend A t + 1) * t⁻¹ := mul_pos (by linarith) (inv_pos.2 ht0)
  have hpt : ∀ y, ENNReal.ofReal (kernelT A t y) = ENNReal.ofReal ((t⁻¹) ^ 2) *
      ENNReal.ofReal (-Real.log y * Real.exp (Real.log y * ((extend A t + 1) * t⁻¹ - 1))) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity), kernelT]
    ring_nf
  simp only [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_gamma hb0, ← ENNReal.ofReal_mul
    (by positivity)]
  congr 1
  field_simp

end PickandsSpearman

open PickandsSpearman

private theorem pickands_eq_sum (t : ℝ) :
    C2Probe.pickands t = ∑ i, max (aSix i * t) (bSix i * (1 - t)) := by
  simp [C2Probe.pickands, Fin.sum_univ_succ, aSix, bSix]
  ring

private theorem six_cdf_eq_kernel {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    copulaCDF aSix bSix u v = kernel C2Probe.pickands u v := by
  have hl := Real.log_neg hu.1 hu.2
  have hm := Real.log_neg hv.1 hv.2
  have hd : Real.log u + Real.log v < 0 := by linarith
  have ht : Real.log v / (Real.log u + Real.log v) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos_of_neg_of_neg hm hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  have hr : 0 ≤ -(Real.log u + Real.log v) := by linarith
  rw [cdf_log_formula aSix bSix aSix_pos bSix_pos ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩,
    kernel, Real.log_mul hu.1.ne' hv.1.ne', extend_eq ht, ← C2Probe.pickands_symm,
    pickands_eq_sum]
  congr 1
  rw [← neg_inj, neg_neg, ← neg_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ hr]
  congr 1 <;> field_simp [hd.ne] <;> ring

private theorem pickands_pos (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 < C2Probe.pickands t := by
  exact ht.1.trans_le ((le_max_left t (1 - t)).trans (C2Probe.pickands_bounds
    (Ioo_subset_Icc_self ht)).1)

private theorem six_cdf_lintegral :
    (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (copulaCDF aSix bSix u v)) =
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, ((1 + C2Probe.pickands t) ^ 2)⁻¹) := by
  have h₁ : (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (copulaCDF aSix bSix u v)) =
      ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (kernelT C2Probe.pickands t v) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro v hv
    simp only
    rw [← lintegral_kernel hv]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [six_cdf_eq_kernel hu hv]
  have hm : Measurable (Function.uncurry fun v t ↦ ENNReal.ofReal (kernelT C2Probe.pickands t v)) :=
    ENNReal.measurable_ofReal.comp (measurable_kernelT C2Probe.pickands_continuous)
  rw [h₁, lintegral_lintegral_swap hm.aemeasurable]
  have h₂ (t : ℝ) (ht : t ∈ Ioo 0 1) :
      (∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (kernelT C2Probe.pickands t v)) =
      ENNReal.ofReal (((1 + C2Probe.pickands t) ^ 2)⁻¹) := by
    rw [lintegral_kernelT pickands_pos ht, extend_eq ht, one_div, add_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo h₂,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn (fun t ↦ ((1 + C2Probe.pickands t) ^ 2)⁻¹) (Ioo (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne ?_ ?_
    · exact (((measurable_const.add C2Probe.pickands_continuous.measurable).pow_const 2).inv).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ ?_)
      have hp := pickands_pos t ht
      have hpow : 1 ≤ (1 + C2Probe.pickands t) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (inv_le_one₀ (by positivity)).2 hpow
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)).symm

end C2Kendall

end

section

open MeasureTheory Set
open scoped ENNReal

namespace C2Kendall

noncomputable def uniform01 : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform01 where
  measure_univ := by
    rw [uniform01, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num

local notation "μ₆" => copulaLaw aSix bSix

private theorem cdf_measure (u v : ℝ) :
    ENNReal.ofReal (copulaCDF aSix bSix u v) = μ₆ (Iic u ×ˢ Iic v) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem six_ae_square : ∀ᵐ p ∂μ₆, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h₁ : ∀ᵐ p ∂μ₆, p ∈ Iic (1 : ℝ) ×ˢ Iic (1 : ℝ) := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Iic.prod measurableSet_Iic)).2
    rw [← cdf_measure, cdf_left aSix bSix aSix_pos bSix_pos aSix_sum (by simp), ENNReal.ofReal_one]
  have h₂ : ∀ᵐ p ∂μ₆, 0 < p.1 ∧ 0 < p.2 := by
    have h := measurable_observation aSix bSix
    change ∀ᵐ p ∂(clockLaw 6).map (observation aSix bSix), 0 < p.1 ∧ 0 < p.2
    rw [ae_map_iff h.aemeasurable]
    · exact ae_of_all _ fun _ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
  filter_upwards [h₁, h₂] with p hp hn
  exact ⟨⟨hn.1.le, hp.1⟩, ⟨hn.2.le, hp.2⟩⟩

private theorem uniform01_apply_Iic (t : ℝ) :
    uniform01 (Iic t) = ENNReal.ofReal (min t 1) := by
  rw [uniform01, Measure.restrict_apply measurableSet_Iic,
    show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) by ext x; simp [and_left_comm],
    Real.volume_Icc, sub_zero]

private theorem six_uniform_marginals :
    (μ₆).map Prod.fst = uniform01 ∧ (μ₆).map Prod.snd = uniform01 := by
  have left (t : ℝ) :
      (μ₆).map Prod.fst (Iic t) = μ₆ (Iic t ×ˢ Iic 1) := by
    rw [Measure.map_apply measurable_fst measurableSet_Iic]
    apply measure_congr
    filter_upwards [six_ae_square] with p hp
    exact propext ⟨fun ht ↦ ⟨ht, hp.2.2⟩, fun ht ↦ ht.1⟩
  have right (t : ℝ) :
      (μ₆).map Prod.snd (Iic t) = μ₆ (Iic 1 ×ˢ Iic t) := by
    rw [Measure.map_apply measurable_snd measurableSet_Iic]
    apply measure_congr
    filter_upwards [six_ae_square] with p hp
    exact propext ⟨fun ht ↦ ⟨hp.1.2, ht⟩, fun ht ↦ ht.2⟩
  constructor
  · apply Measure.ext_of_Iic
    intro t
    rw [uniform01_apply_Iic, left, ← cdf_measure]
    rcases le_or_gt t 0 with ht | ht
    · rw [cdf_zero_left aSix bSix ht, min_eq_left (ht.trans zero_le_one), ENNReal.ofReal_eq_zero.2 ht,
        ENNReal.ofReal_zero]
    · rcases le_or_gt t 1 with ht₁ | ht₁
      · rw [min_eq_left ht₁, cdf_left aSix bSix aSix_pos bSix_pos aSix_sum ⟨ht.le, ht₁⟩]
      · rw [min_eq_right ht₁.le, cdf_measure, ENNReal.ofReal_one]
        apply (mem_ae_iff_prob_eq_one (measurableSet_Iic.prod measurableSet_Iic)).1
        exact six_ae_square.mono fun _ hp ↦ ⟨hp.1.2.trans ht₁.le, hp.2.2⟩
  · apply Measure.ext_of_Iic
    intro t
    rw [uniform01_apply_Iic, right, ← cdf_measure]
    rcases le_or_gt t 0 with ht | ht
    · rw [cdf_zero_right aSix bSix ht, min_eq_left (ht.trans zero_le_one), ENNReal.ofReal_eq_zero.2 ht,
        ENNReal.ofReal_zero]
    · rcases le_or_gt t 1 with ht₁ | ht₁
      · rw [min_eq_left ht₁, cdf_right aSix bSix aSix_pos bSix_pos bSix_sum ⟨ht.le, ht₁⟩]
      · rw [min_eq_right ht₁.le, cdf_measure, ENNReal.ofReal_one]
        apply (mem_ae_iff_prob_eq_one (measurableSet_Iic.prod measurableSet_Iic)).1
        exact six_ae_square.mono fun _ hp ↦ ⟨hp.1.2, hp.2.2.trans ht₁.le⟩

private noncomputable def upper (x y : ℝ) : ℝ≥0∞ :=
  if x ≤ y then 1 else 0

private theorem measurable_upper : Measurable (Function.uncurry upper) :=
  measurable_const.ite (measurableSet_le measurable_fst measurable_snd) measurable_const

private theorem upper_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫⁻ u, upper x u ∂uniform01) = ENNReal.ofReal (1 - x) := by
  have h : upper x = (Ici x).indicator (1 : ℝ → ℝ≥0∞) := by
    ext u
    simp [upper, Set.indicator, mem_Ici]
  rw [h, lintegral_indicator_one measurableSet_Ici, uniform01,
    Measure.restrict_apply measurableSet_Ici,
    show Ici x ∩ Icc (0 : ℝ) 1 = Icc x 1 from by ext u; simp only [mem_inter_iff, mem_Ici, mem_Icc]; exact
      ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.1.trans h.1, h.2⟩⟩,
    Real.volume_Icc]

private theorem cdf_integral_eq_reflected_moment :
    (∫⁻ v, ∫⁻ u, ENNReal.ofReal (copulaCDF aSix bSix u v) ∂uniform01 ∂uniform01) =
      ENNReal.ofReal (∫ p, (1 - p.1) * (1 - p.2) ∂μ₆) := by
  let f (q p : ℝ × ℝ) := upper p.1 q.1 * upper p.2 q.2
  have hf : Measurable (Function.uncurry f) := by
    exact (measurable_upper.comp (by fun_prop :
      Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.2.1, z.1.1)))).mul
      (measurable_upper.comp (by fun_prop :
        Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.2.2, z.1.2))))
  have hf' : Measurable (fun q ↦ ∫⁻ p, f q p ∂μ₆) := hf.lintegral_prod_right
  have hpoint (u v : ℝ) : ENNReal.ofReal (copulaCDF aSix bSix u v) =
      ∫⁻ p, f (u, v) p ∂μ₆ := by
    rw [cdf_measure, ← lintegral_indicator_one (measurableSet_Iic.prod measurableSet_Iic)]
    apply lintegral_congr
    intro p
    by_cases h₁ : p.1 ≤ u <;> by_cases h₂ : p.2 ≤ v <;> simp [f, upper, Set.indicator, Prod.le_def, h₁, h₂]
  simp_rw [hpoint]
  rw [← lintegral_prod_symm _ hf'.aemeasurable, lintegral_lintegral_swap hf.aemeasurable]
  have he : (fun p : ℝ × ℝ ↦ ∫⁻ q, f q p ∂uniform01.prod uniform01) =ᵐ[μ₆]
      fun p ↦ ENNReal.ofReal ((1 - p.1) * (1 - p.2)) := by
    filter_upwards [six_ae_square] with p hp
    have hm (x : ℝ) : Measurable (upper x) :=
      measurable_upper.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ q, upper p.1 q.1 * upper p.2 q.2 ∂uniform01.prod uniform01) = _
    rw [lintegral_prod_mul (hm _).aemeasurable (hm _).aemeasurable, upper_integral hp.1, upper_integral hp.2,
      ENNReal.ofReal_mul (sub_nonneg.mpr hp.1.2)]
  rw [lintegral_congr_ae he]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (1 - p.1) * (1 - p.2)) μ₆ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [six_ae_square] with p hp
    have h₁ := sub_nonneg.mpr hp.1.2
    have h₂ := sub_nonneg.mpr hp.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hp.1.1) h₂).trans (by simpa using sub_le_self 1 hp.2.1)
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (six_ae_square.mono fun p hp ↦ mul_nonneg (sub_nonneg.mpr hp.1.2) (sub_nonneg.mpr hp.2.2))).symm

private theorem integral_uniform01_id : (∫ x, x ∂uniform01) = 1 / 2 := by
  rw [uniform01, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  norm_num

private theorem reflected_moment_eq :
    (∫ p, (1 - p.1) * (1 - p.2) ∂μ₆) = ∫ p, p.1 * p.2 ∂μ₆ := by
  have hfst : (∫ p : ℝ × ℝ, p.1 ∂μ₆) = 1 / 2 := by
    change (∫ p : ℝ × ℝ, id (Prod.fst p) ∂μ₆) = _
    rw [← integral_map measurable_fst.aemeasurable (continuous_id.aestronglyMeasurable (μ := (μ₆).map Prod.fst)),
      six_uniform_marginals.1]
    exact integral_uniform01_id
  have hsnd : (∫ p : ℝ × ℝ, p.2 ∂μ₆) = 1 / 2 := by
    change (∫ p : ℝ × ℝ, id (Prod.snd p) ∂μ₆) = _
    rw [← integral_map measurable_snd.aemeasurable (continuous_id.aestronglyMeasurable (μ := (μ₆).map Prod.snd)),
      six_uniform_marginals.2]
    exact integral_uniform01_id
  have hi₁ : Integrable (Prod.fst : ℝ × ℝ → ℝ) μ₆ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    exact six_ae_square.mono fun p hp ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hp.1.1] using hp.1.2
  have hi₂ : Integrable (Prod.snd : ℝ × ℝ → ℝ) μ₆ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    exact six_ae_square.mono fun p hp ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hp.2.1] using hp.2.2
  have hi₃ : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) μ₆ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [six_ae_square] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1.1 hp.2.1)]
    exact (mul_le_mul_of_nonneg_right hp.1.2 hp.2.1).trans (by simpa using hp.2.2)
  have hi₄ : Integrable (fun p : ℝ × ℝ ↦ 1 - p.1) μ₆ :=
    (integrable_const (1 : ℝ)).sub hi₁
  have hi₅ : Integrable (fun p : ℝ × ℝ ↦ 1 - p.1 - p.2) μ₆ := hi₄.sub hi₂
  calc
    _ = ∫ p, (1 - p.1 - p.2) + p.1 * p.2 ∂μ₆ := integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    _ = _ := by
      rw [integral_add hi₅ hi₃, integral_sub hi₄ hi₂, integral_sub (integrable_const (1 : ℝ)) hi₁,
        integral_const, hfst, hsnd]
      norm_num

/-- Spearman's rho in its normalized mixed-moment form for uniform coordinates. -/
noncomputable def spearmanRho (μ : Measure (ℝ × ℝ)) : ℝ :=
  12 * (∫ p, p.1 * p.2 ∂μ) - 3

private theorem six_spearmanRho : spearmanRho μ₆ = 2143595 / 38780379 := by
  have h : (∫⁻ v, ∫⁻ u, ENNReal.ofReal (copulaCDF aSix bSix u v) ∂uniform01 ∂uniform01) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ((1 + C2Probe.pickands t) ^ 2)⁻¹) := by
    simp only [uniform01]
    simpa only [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))] using six_cdf_lintegral
  rw [cdf_integral_eq_reflected_moment, reflected_moment_eq] at h
  have hn : 0 ≤ ∫ p, p.1 * p.2 ∂μ₆ :=
    integral_nonneg_of_ae (six_ae_square.mono fun p hp ↦ mul_nonneg hp.1.1 hp.2.1)
  have hi : 0 ≤ ∫ t in (0 : ℝ)..1, ((1 + C2Probe.pickands t) ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ ↦ by positivity
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hi] at he
  rw [spearmanRho, he, C2Probe.pickands_spearman_integral]

/-- A bivariate max-stable copula law in the real-plane probability-measure representation. -/
def IsMaxStableCopulaLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map Prod.fst = uniform01 ∧ μ.map Prod.snd = uniform01 ∧
    ∀ u v r : ℝ, u ∈ Icc 0 1 → v ∈ Icc 0 1 → 0 < r →
      (μ (Iic (u ^ r) ×ˢ Iic (v ^ r))).toReal = (μ (Iic u ×ˢ Iic v)).toReal ^ r

noncomputable def c2Ceiling (t : ℝ) : ℝ :=
  3 * t / (2 + t ^ 3) - (1 - t) ^ 2 * t ^ 4 / 3

private theorem six_maxStable_counterexample :
    IsMaxStableCopulaLaw μ₆ ∧ kendallTau μ₆ = 334 / 9065 ∧
      spearmanRho μ₆ = 2143595 / 38780379 ∧
      spearmanRho μ₆ - 3 * kendallTau μ₆ / 2 = 2718796 / 351544135635 ∧
      c2Ceiling (kendallTau μ₆) < spearmanRho μ₆ := by
  refine ⟨⟨inferInstance, six_uniform_marginals.1, six_uniform_marginals.2,
    fun _ _ _ hu hv hr ↦ max_stable aSix bSix aSix_pos bSix_pos hu hv hr⟩,
    six_kendallTau, six_spearmanRho, ?_, ?_⟩
  · rw [six_kendallTau, six_spearmanRho]
    norm_num
  · rw [six_kendallTau, six_spearmanRho, c2Ceiling]
    norm_num

/-- The upper inequality in Schreyer–Paulin–Trutschnig (C2). -/
noncomputable def claim : Prop :=
  ∀ μ : Measure (ℝ × ℝ), IsMaxStableCopulaLaw μ → spearmanRho μ ≤ c2Ceiling (kendallTau μ)

/-- The six-clock law violates (C2) with both correlations computed from its probability measure. -/
theorem result : ¬ claim := by
  intro h
  rcases six_maxStable_counterexample with ⟨hμ, _, _, _, hgap⟩
  exact hgap.not_ge (h μ₆ hμ)

end C2Kendall

end
