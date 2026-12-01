/- GID: D5/S3/Observer/Hilbert/NymanDyadicQuadrature
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanDyadicQuadrature
   mirror-E: none(waiver:universal-quadrature-bound)
   anchors: []
   utility: none
   digest: Dyadic reciprocal-cell polynomial integration controls weighted prefix error. -/

module

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial approximation to the reciprocal-square density on dyadic cells. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanDyadicQuadrature

open Finset

private theorem inverse_square_partial_error (x : ℝ) (h : |x| ≤ 1 / 3) (N : ℕ) :
    |1 / (1 + x) ^ 2 - ∑ n ∈ range N, ((n : ℝ) + 1) * (-x)^n| ≤
      3 * (2 / 3 : ℝ)^N := by
  let f (n : ℕ) : ℝ := ((n : ℝ) + 1) * (-x)^n
  have hx : ‖-x‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs]
    linarith
  have hf : HasSum f (1 / (1 + x)^2) := by
    simpa [f, Nat.choose_one_right, sub_neg_eq_add] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := -x) hx)
  have hpoint (n : ℕ) : ‖f n‖ ≤ (2 / 3 : ℝ)^n := by
    have hcoeff : (n : ℝ) + 1 ≤ 2 ^ n := by
      exact_mod_cast (show n + 1 ≤ 2 ^ n by
        simpa using Nat.choose_succ_le_two_pow n 1)
    calc
      ‖f n‖ = ((n : ℝ)+1) * |x|^n := by
        simp [f, norm_mul, norm_pow, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
      _ ≤ (2 : ℝ)^n * (1/3 : ℝ)^n := by
        exact mul_le_mul hcoeff (pow_le_pow_left₀ (abs_nonneg x) h n)
          (by positivity) (by positivity)
      _ = (2/3 : ℝ)^n := by rw [← mul_pow]; norm_num
  have hbound := norm_sub_le_of_geometric_bound_of_hasSum
    (C := 1) (r := (2 / 3 : ℝ)) (by norm_num)
    (fun n ↦ by simpa only [one_mul] using hpoint n) hf N
  rw [Real.norm_eq_abs, abs_sub_comm] at hbound
  norm_num at hbound
  simpa [f, div_eq_mul_inv, mul_comm] using hbound

private theorem dyadic_inverse_square_approximation
    (L : ℕ) {center u : ℝ} (hc : 0 < center)
    (hlo : 2 * center / 3 ≤ u) (hhi : u ≤ 4 * center / 3) :
    |1 / u ^ 2 - (1 / center ^ 2) *
        (∑ n ∈ range (2 * L + 4), ((n : ℝ) + 1) * (1 - u / center)^n)| ≤
      (1 / center ^ 2) * (1 / 2 : ℝ)^L := by
  have huz : 0 < u := lt_of_lt_of_le (by positivity) hlo
  have hlo' : (2 / 3 : ℝ) ≤ u / center :=
    (le_div_iff₀ hc).2 (by linarith)
  have hhi' : u / center ≤ (4 / 3 : ℝ) :=
    (div_le_iff₀ hc).2 (by linarith)
  have hz : |u / center - 1| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hseries := inverse_square_partial_error (u / center - 1) hz (2 * L + 4)
  have hpower : 3 * (2 / 3 : ℝ)^(2 * L + 4) ≤ (1/2 : ℝ)^L := by
    rw [pow_add, pow_mul]
    have hh : ((2 / 3 : ℝ)^2)^L ≤ (1/2 : ℝ)^L :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    calc
      _ ≤ 1 * ((2 / 3 : ℝ)^2)^L := by
        have h₀ : 3 * (2 / 3 : ℝ)^4 ≤ 1 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ ((2 / 3 : ℝ)^2)^L by positivity)]
      _ ≤ _ := by simpa using hh
  have hre : 1 / u ^ 2 = (1 / center ^ 2) * (1 / (1 + (u / center - 1)) ^ 2) := by
    rw [show 1 + (u / center - 1) = u / center by ring]
    field_simp
  have hneg : -(u / center - 1) = 1 - u / center := by ring
  rw [hneg] at hseries
  rw [hre, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 1 / center ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (hseries.trans hpower) (by positivity)

open MeasureTheory Set

@[expose] noncomputable def inverseSquarePolynomial (L : ℕ) (center u : ℝ) : ℝ :=
  (1 / center ^ 2) * ∑ n ∈ range (2 * L + 4), ((n : ℝ) + 1) * (1 - u / center)^n

private theorem dyadic_weighted_cell_error (L : ℕ) {center j : ℝ}
    (hc : 0 < center) (hlo : 2 * center / 3 ≤ j)
    (hhi : j + 1 ≤ 4 * center / 3) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1)
    (hwNorm : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → |w t| ≤ 1) :
    |(∫ t in (0 : ℝ)..1, w t * (1 / (j + t)^2)) -
        (∫ t in (0 : ℝ)..1, w t * inverseSquarePolynomial L center (j + t))| ≤
      (1 / center ^ 2) * (1 / 2 : ℝ)^L := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hcont₁ : ContinuousOn (fun t : ℝ ↦ 1 / (j + t)^2) (Icc 0 1) := by
    refine continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn ?_
    intro t ht
    have hj : 0 < j := lt_of_lt_of_le (by positivity) hlo
    exact pow_ne_zero 2 (by linarith [ht.1])
  have hcont₂ : Continuous (fun t : ℝ ↦ inverseSquarePolynomial L center (j + t)) := by
    unfold inverseSquarePolynomial
    fun_prop
  have hi₁ : IntervalIntegrable (fun t ↦ w t * (1 / (j + t)^2)) volume 0 1 := by
    apply hw.mul_continuousOn
    rwa [uIcc_of_le h01]
  have hi₂ : IntervalIntegrable (fun t ↦ w t * inverseSquarePolynomial L center (j + t)) volume 0 1 :=
    hw.mul_continuousOn hcont₂.continuousOn
  rw [← intervalIntegral.integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun t ↦ w t * (1 / (j + t)^2) -
      w t * inverseSquarePolynomial L center (j + t))
    (a := 0) (b := 1)
    (C := (1 / center ^ 2) * (1 / 2 : ℝ)^L) ?_
  · simpa using hbound
  · filter_upwards [hwNorm] with t hweight
    intro ht
    rw [uIoc_of_le h01] at ht
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlow : 2 * center / 3 ≤ j + t := by linarith [ht.1]
    have hhigh : j + t ≤ 4 * center / 3 := by linarith [ht.2]
    have herror := dyadic_inverse_square_approximation L hc hlow hhigh
    have hwt := hweight ht
    simpa only [one_mul, inverseSquarePolynomial] using
      mul_le_mul hwt herror (abs_nonneg _) zero_le_one

@[expose] noncomputable def cellBlockCenter (s : ℕ) : ℝ := (3 / 2 : ℝ) * 2 ^ s

private theorem sum_dyadic_block_weights (L : ℕ) :
    (∑ s ∈ range L, (2 : ℝ)^s * (1 / cellBlockCenter s ^ 2)) =
      (8 / 9 : ℝ) * (1 - (1 / 2 : ℝ)^L) := by
  have hterm (s : ℕ) :
      (2 : ℝ)^s * (1 / cellBlockCenter s ^ 2) = (4/9) * (1/2 : ℝ)^s := by
    have hz : (2:ℝ)^s ≠ 0 := by positivity
    rw [cellBlockCenter, div_pow, one_pow, one_div]
    field_simp
    ring
  simp_rw [hterm, ← mul_sum]
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

@[expose] noncomputable def weightedPrefix (L : ℕ) (w : ℕ → ℝ → ℝ) : ℝ :=
  ∑ s ∈ range L, ∑ j ∈ Ico (2^s) (2^(s+1)),
    ∫ t in (0 : ℝ)..1, w j t * (1 / ((j : ℝ) + t)^2)

@[expose] noncomputable def dyadicQuadrature (L : ℕ) (w : ℕ → ℝ → ℝ) : ℝ :=
  ∑ s ∈ range L, ∑ j ∈ Ico (2^s) (2^(s+1)),
    ∫ t in (0 : ℝ)..1, w j t * inverseSquarePolynomial L (cellBlockCenter s) (j+t)

/-- The normalized dyadic block weights give a finite geometric factor in the prefix error.
The integrable weight on each retained cell is bounded in absolute value by one almost everywhere. -/
theorem dyadic_weighted_prefix_error (L : ℕ) (w : ℕ → ℝ → ℝ)
    (hw : ∀ j ∈ Finset.Ico 1 (2^L), IntervalIntegrable (w j) volume 0 1)
    (hwNorm : ∀ j ∈ Finset.Ico 1 (2^L), ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → |w j t| ≤ 1) :
    |weightedPrefix L w - dyadicQuadrature L w| ≤
      (8 / 9 : ℝ) * (1 - (1 / 2 : ℝ)^L) * (1 / 2 : ℝ)^L := by
  let f (j : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, w j t * (1 / ((j : ℝ)+t)^2)
  let g (s j : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, w j t * inverseSquarePolynomial L (cellBlockCenter s) (j+t)
  change |(∑ s ∈ range L, ∑ j ∈ Ico (2^s) (2^(s+1)), f j) -
    (∑ s ∈ range L, ∑ j ∈ Ico (2^s) (2^(s+1)), g s j)| ≤ _
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ range L, (2:ℝ)^s * ((1 / cellBlockCenter s ^ 2) * (1 / 2 : ℝ)^L) := by
      apply sum_le_sum
      intro s hs
      have hcard : #(Ico (2^s) (2^(s+1)) : Finset ℕ) = 2^s := by
        rw [Nat.card_Ico, pow_succ]
        omega
      apply (abs_sum_le_sum_abs _ _).trans
      have hconstant :
          (∑ _j ∈ Ico (2^s) (2^(s+1)), (1 / cellBlockCenter s ^ 2) * (1 / 2 : ℝ)^L) =
            (2:ℝ)^s * ((1 / cellBlockCenter s ^ 2) * (1 / 2 : ℝ)^L) := by
        rw [sum_const, nsmul_eq_mul, hcard]
        norm_cast
      rw [← hconstant]
      apply sum_le_sum
      intro j hj
      have hjl : (2:ℝ)^s ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      have hjr : (j:ℝ) + 1 ≤ (2:ℝ)^(s+1) := by
        exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.mp hj).2)
      have hlo : 2 * cellBlockCenter s / 3 ≤ j := by
        unfold cellBlockCenter
        convert hjl using 1
        ring
      have hhi : (j:ℝ) + 1 ≤ 4 * cellBlockCenter s / 3 := by
        unfold cellBlockCenter
        rw [pow_succ] at hjr
        convert hjr using 1
        ring
      have hjScope : j ∈ Finset.Ico 1 (2^L) := by
        have hsl : s + 1 ≤ L := mem_range.1 hs
        have hpos : 0 < (2 : ℕ)^s := by positivity
        exact Finset.mem_Ico.2 ⟨hpos.trans_le (Finset.mem_Ico.1 hj).1,
          (Finset.mem_Ico.1 hj).2.trans_le (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hsl)⟩
      exact dyadic_weighted_cell_error L (by unfold cellBlockCenter; positivity)
        hlo hhi (hw j hjScope) (hwNorm j hjScope)
    _ = (∑ s ∈ range L, (2:ℝ)^s * (1 / cellBlockCenter s ^ 2)) * (1 / 2 : ℝ)^L := by
      simp_rw [← mul_assoc, sum_mul]
    _ = _ := by rw [sum_dyadic_block_weights]

end D5.S3.Observer.Hilbert.NymanDyadicQuadrature
