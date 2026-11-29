/- GID: D5/S3/Zeros/Repulsion/AffineEnvelope
   generality: G
   mirror-B: D5/B/S3/Zeros/Repulsion/AffineEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive smooth weight controls the joint affine envelope cost. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive common weight bounds affine endpoint and derivative energy. -/

noncomputable section

open scoped RealInnerProductSpace
open intervalIntegral

namespace D5.S3.Zeros.Repulsion.AffineEnvelope

private def weight (d y : ℝ) : ℝ := Real.sqrt (y ^ 2 + d + d ^ 2)

private theorem weight_pos {d : ℝ} (hd : 0 < d) (y : ℝ) : 0 < weight d y := by
  unfold weight
  exact Real.sqrt_pos.2 (by positivity)

private theorem weight_sq {d : ℝ} (hd : 0 < d) (y : ℝ) :
    weight d y ^ 2 = y ^ 2 + d + d ^ 2 := Real.sq_sqrt (by positivity)

private theorem argument_pos {d : ℝ} (hd : 0 < d) (y : ℝ) : 0 < y + weight d y := by
  have hs := weight_sq hd y
  have hp := weight_pos hd y
  nlinarith [sq_nonneg y]

private theorem weight_deriv {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (weight d) (y / weight d y) y := by
  have h := (((hasDerivAt_id y).pow 2).add_const d |>.add_const (d ^ 2)).sqrt
    (show y ^ 2 + d + d ^ 2 ≠ 0 by positivity)
  convert h using 1 <;> try rfl
  dsimp [weight]
  ring

private theorem log_deriv {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (fun t => Real.log (t + weight d t)) (1 / weight d y) y := by
  have h := ((hasDerivAt_id y).add (weight_deriv hd y)).log
    (argument_pos hd y).ne'
  simp only [Pi.add_apply, id_eq] at h
  convert h using 1
  field_simp [(weight_pos hd y).ne', (argument_pos hd y).ne']
  ring

private theorem affine_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u b : E) (y : ℝ) :
    ‖u + y • b‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u b * y + ‖b‖ ^ 2 * y ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

private def primitive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u b : E) (d y : ℝ) : ℝ :=
  ‖u‖ ^ 2 * Real.log (y + weight d y) +
    (‖b‖ ^ 2 * y + 2 * inner ℝ u b) * weight d y

private theorem primitive_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u b : E) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    HasDerivAt (primitive u b d)
      (‖u + y • b‖ ^ 2 / weight d y + ‖b‖ ^ 2 * weight d y) y := by
  have h := ((log_deriv hd y).const_mul (‖u‖ ^ 2)).add
    ((((hasDerivAt_id y).const_mul (‖b‖ ^ 2)).add_const (2 * inner ℝ u b)).mul
      (weight_deriv hd y))
  convert h using 1 <;> try rfl
  dsimp
  rw [affine_norm_sq]
  ring

private theorem weighted_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u b : E) {d : ℝ} (hd : 0 < d) :
    2 * ‖b‖ * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖u + y • b‖) ≤
      Real.log ((1 + d) / d) * ‖u‖ ^ 2 + (1 / 2 + d) * ‖b‖ ^ 2 := by
  have hn : Continuous (fun y : ℝ => ‖u + y • b‖) := by fun_prop
  have hw : Continuous (weight d) := by unfold weight; fun_prop
  have hf : Continuous (fun y : ℝ =>
      ‖u + y • b‖ ^ 2 / weight d y + ‖b‖ ^ 2 * weight d y) := by
    exact ((hn.pow 2).div hw (fun y => (weight_pos hd y).ne')).add
      (continuous_const.mul hw)
  have hftc := integral_eq_sub_of_hasDerivAt
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun y _ => primitive_deriv u b hd y) (hf.intervalIntegrable _ _)
  have hmono := integral_mono_on (μ := MeasureTheory.volume)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) ((continuous_const.mul hn).intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)
    (fun y _ => show 2 * ‖b‖ * ‖u + y • b‖ ≤
      ‖u + y • b‖ ^ 2 / weight d y + ‖b‖ ^ 2 * weight d y from by
        calc
          2 * ‖b‖ * ‖u + y • b‖ ≤
              (‖u + y • b‖ ^ 2 + ‖b‖ ^ 2 * weight d y ^ 2) / weight d y :=
            (le_div_iff₀ (weight_pos hd y)).2 (by
              nlinarith [sq_nonneg (‖u + y • b‖ - ‖b‖ * weight d y)])
          _ = ‖u + y • b‖ ^ 2 / weight d y + ‖b‖ ^ 2 * weight d y := by
            field_simp [(weight_pos hd y).ne']
            <;> ring)
  simp only [Pi.mul_apply] at hmono
  rw [integral_const_mul, hftc] at hmono
  have hw (y : ℝ) (hy : y ^ 2 = 1 / 4) : weight d y = 1 / 2 + d := by
    unfold weight
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [hy]
    ring
  have hp := hw (1 / 2) (by norm_num)
  have hm := hw (-1 / 2) (by norm_num)
  dsimp [primitive] at hmono
  rw [hp, hm] at hmono
  have ha : (1 / 2 : ℝ) + (1 / 2 + d) = 1 + d := by ring
  have hb : (-1 / 2 : ℝ) + (1 / 2 + d) = d := by ring
  rw [ha, hb] at hmono
  have he : Real.log ((1 + d) / d) = Real.log (1 + d) - Real.log d :=
    Real.log_div (by positivity) hd.ne'
  rw [he]
  nlinarith [hmono]

private theorem log_constant : Real.log 21601 < 10 := by
  have hs := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 8
  have hnum : (155 / 21 : ℝ) ≤ Real.exp 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs ⊢
    exact hs
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 155 / 21) hnum 5
  have he : Real.exp 10 = Real.exp 2 ^ 5 := by
    convert Real.exp_nat_mul (2 : ℝ) 5 using 1
    norm_num
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 21601)).2
  rw [he]
  norm_num at hp ⊢
  linarith

/-- The endpoint and derivative cost of an affine envelope is bounded by its
centered diagonal energy, uniformly in Hilbert dimension and including zero vectors. -/
theorem affine_envelope_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u b : E) :
    ‖u - (1 / 2 : ℝ) • b‖ ^ 2 + ‖u + (1 / 2 : ℝ) • b‖ ^ 2 +
      2 * ‖b‖ * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖u + y • b‖) ≤
      (12 + 1 / 1800 : ℝ) * (‖u‖ ^ 2 + ‖b‖ ^ 2 / 12) := by
  have h := weighted_bound u b (d := 1 / 21600) (by norm_num)
  norm_num at h
  have hl := mul_le_mul_of_nonneg_right (le_of_lt log_constant) (sq_nonneg ‖u‖)
  have hn := affine_norm_sq u b (1 / 2)
  have hm := affine_norm_sq u b (-1 / 2)
  rw [neg_div, neg_smul, ← sub_eq_add_neg] at hm
  nlinarith [sq_nonneg ‖u‖]

#print axioms affine_envelope_le

end D5.S3.Zeros.Repulsion.AffineEnvelope
