/- GID: D5/S3/Weil/ZeroData/CenteredLi/Discrepancy
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Discrepancy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parseval controls a boundary term and two discrepancy Fourier densities. -/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import D5.S3.Analytic.Oscillation.OrdinateCounting

open Set Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

private def sampleVector (f : ℕ → ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n => f n

private def sampleL2 (f : ℕ → ℝ) (N : ℕ) : ℝ := ‖sampleVector f N‖

private lemma sampleL2_nonneg (f : ℕ → ℝ) (N : ℕ) : 0 ≤ sampleL2 f N :=
  norm_nonneg _

private lemma sampleL2_sq (f : ℕ → ℝ) (N : ℕ) :
    sampleL2 f N ^ 2 = ∑ n ∈ Finset.range N, f n ^ 2 := by
  rw [sampleL2, EuclideanSpace.real_norm_sq_eq]
  exact Fin.sum_univ_eq_sum_range (fun n => f n ^ 2) N

private lemma sampleL2_eq_sqrt (f : ℕ → ℝ) (N : ℕ) :
    sampleL2 f N = Real.sqrt (∑ n ∈ Finset.range N, f n ^ 2) := by
  rw [← sampleL2_sq, Real.sqrt_sq (sampleL2_nonneg f N)]

private lemma sampleVector_add (f g : ℕ → ℝ) (N : ℕ) :
    sampleVector (fun n => f n + g n) N = sampleVector f N + sampleVector g N := by
  ext n
  rfl

private lemma sampleL2_add_le (f g : ℕ → ℝ) (N : ℕ) :
    sampleL2 (fun n => f n + g n) N ≤ sampleL2 f N + sampleL2 g N := by
  simpa only [sampleL2, sampleVector_add] using
    norm_add_le (sampleVector f N) (sampleVector g N)

private lemma sampleL2_neg (f : ℕ → ℝ) (N : ℕ) :
    sampleL2 (fun n => -f n) N = sampleL2 f N := by
  unfold sampleL2
  have h : sampleVector (fun n => -f n) N = -sampleVector f N := by ext n; rfl
  rw [h, norm_neg]

private lemma sampleL2_congr {f g : ℕ → ℝ} (N : ℕ)
    (h : ∀ n < N, f n = g n) : sampleL2 f N = sampleL2 g N := by
  unfold sampleL2
  congr 1
  ext n
  exact h n n.isLt

private lemma sampleL2_bound {f : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∑ n ∈ Finset.range N, f n ^ 2 ≤ B ^ 2) :
    sampleL2 f N ≤ B := by
  nlinarith only [sampleL2_nonneg f N, sampleL2_sq f N, hf, hB]

private lemma sampleL2_uniform {f : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n < N, |f n| ≤ B) :
    sampleL2 f N ≤ Real.sqrt N * B := by
  apply sampleL2_bound (mul_nonneg (Real.sqrt_nonneg _) hB)
  calc
    ∑ n ∈ Finset.range N, f n ^ 2 ≤ ∑ _n ∈ Finset.range N, B ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hp : |f n| ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hf n (Finset.mem_range.mp hn)) 2
      simpa only [sq_abs] using hp
    _ = (Real.sqrt N * B) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)]

private lemma sampleL2_mul_index {f : ℕ → ℝ} {N : ℕ} :
    sampleL2 (fun n => (n : ℝ) * f n) N ≤ (N - 1 : ℕ) * sampleL2 f N := by
  have hc : 0 ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  apply sampleL2_bound (mul_nonneg hc (sampleL2_nonneg f N))
  simp only [mul_pow]
  rw [sampleL2_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
  exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hn)

private lemma circleInterval_lt : -Real.pi < Real.pi := by linarith [Real.pi_pos]

/-- The unnormalized Fourier integral on a full angle interval. -/
def angleCoefficient (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi : ℂ) * fourierCoeffOn circleInterval_lt f (-(n : ℤ))

theorem angleCoefficient_eq_integral (f : ℝ → ℂ) (n : ℕ) :
    angleCoefficient f n =
      ∫ x in -Real.pi..Real.pi, f x *
        Complex.exp ((n : ℂ) * (Complex.I * (x : ℂ))) := by
  unfold angleCoefficient
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_neg, show Real.pi - -Real.pi = 2 * Real.pi by ring,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]
  push_cast
  have hperiod : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
  rw [← mul_assoc, mul_one_div_cancel hperiod, one_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [fourier_coe_apply]
  simp only [Int.cast_natCast]
  push_cast
  rw [show (Real.pi : ℂ) - -(Real.pi : ℂ) = 2 * (Real.pi : ℂ) by ring]
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) /
      (2 * Real.pi : ℂ) = (n : ℂ) * (Complex.I * (x : ℂ)) := by
    field_simp [hperiod] <;> ring
  rw [heq, mul_comm]

private lemma angleCoefficient_sum_sq_le {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi))) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖angleCoefficient f n‖ ^ 2 ≤
      2 * Real.pi * ∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2 := by
  classical
  let k : ℕ → ℤ := fun n => -(n : ℤ)
  have hk : Function.Injective k := by
    intro n m h
    exact_mod_cast (neg_injective h)
  have hp := hasSum_sq_fourierCoeffOn circleInterval_lt hf
  have hfinite :
      ∑ n ∈ Finset.range N,
        ‖fourierCoeffOn circleInterval_lt f (k n)‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2 := by
    calc
      _ = ∑ i ∈ (Finset.range N).image k,
          ‖fourierCoeffOn circleInterval_lt f i‖ ^ 2 := by
        rw [Finset.sum_image]
        exact fun n _ m _ h => hk h
      _ ≤ _ := by
        simpa only [show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul] using
          sum_le_hasSum ((Finset.range N).image k) (fun i _ => sq_nonneg _) hp
  have hperiod : 0 < 2 * Real.pi := by positivity
  have hcomplexPeriod : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hpoint (n : ℕ) : ‖angleCoefficient f n‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ‖fourierCoeffOn circleInterval_lt f (k n)‖ ^ 2 := by
    rw [angleCoefficient, norm_mul, hcomplexPeriod, mul_pow]
  have hmul := mul_le_mul_of_nonneg_left hfinite (sq_nonneg (2 * Real.pi))
  calc
    ∑ n ∈ Finset.range N, ‖angleCoefficient f n‖ ^ 2 =
        (2 * Real.pi) ^ 2 *
          ∑ n ∈ Finset.range N,
            ‖fourierCoeffOn circleInterval_lt f (k n)‖ ^ 2 := by
      simp_rw [hpoint]
      rw [Finset.mul_sum]
    _ ≤ (2 * Real.pi) ^ 2 *
        ((2 * Real.pi)⁻¹ * ∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2) := hmul
    _ = _ := by field_simp [hperiod.ne']

private lemma sampleL2_angleCoefficient_le {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi))) (N : ℕ) :
    sampleL2 (fun n => (angleCoefficient f n).re) N ≤
      Real.sqrt (2 * Real.pi * ∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2) := by
  rw [sampleL2_eq_sqrt]
  apply Real.sqrt_le_sqrt
  calc
    ∑ n ∈ Finset.range N, (angleCoefficient f n).re ^ 2 ≤
        ∑ n ∈ Finset.range N, ‖angleCoefficient f n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      nlinarith [Complex.sq_norm_sub_sq_re (angleCoefficient f n),
        sq_nonneg (angleCoefficient f n).im]
    _ ≤ _ := angleCoefficient_sum_sq_le hf N

theorem angleCoefficient_real_sum_sq_le {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi))) (N : ℕ) :
    ∑ n ∈ Finset.range N, (angleCoefficient f n).re ^ 2 ≤
      2 * Real.pi * ∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖angleCoefficient f n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      nlinarith [Complex.sq_norm_sub_sq_re (angleCoefficient f n),
        sq_nonneg (angleCoefficient f n).im]
    _ ≤ _ := angleCoefficient_sum_sq_le hf N

/-- Finite Parseval estimate for a boundary term and a differentiated Fourier integral.
The density and change-of-variable identities are supplied separately by the actual kernel. -/
theorem differentiated_angle_parseval {f g : ℝ → ℂ} {b r : ℕ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Ioc (-Real.pi) Real.pi)))
    {N : ℕ} (hN : 1 ≤ N) {B : ℝ}
    (hb : ∀ n < N, |b n| ≤ B)
    (hr : ∀ n < N, r n = b n - (angleCoefficient f n).re -
      (n : ℝ) * (angleCoefficient g n).re) :
    Real.sqrt ((∑ n ∈ Finset.range N, r n ^ 2) / N) ≤
      B + Real.sqrt (2 * Real.pi *
          (∫ x in -Real.pi..Real.pi, ‖f x‖ ^ 2) / N) +
        ((N - 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi *
          (∫ x in -Real.pi..Real.pi, ‖g x‖ ^ 2) / N) := by
  have hB : 0 ≤ B := (abs_nonneg (b 0)).trans
    (hb 0 (lt_of_lt_of_le Nat.zero_lt_one hN))
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsNp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNp
  have htriangle : sampleL2 r N ≤ sampleL2 b N +
      sampleL2 (fun n => (angleCoefficient f n).re) N +
      sampleL2 (fun n => (n : ℝ) * (angleCoefficient g n).re) N := by
    rw [sampleL2_congr N hr]
    calc
      _ ≤ sampleL2 (fun n => b n - (angleCoefficient f n).re) N +
          sampleL2 (fun n : ℕ => -(n : ℝ) * (angleCoefficient g n).re) N := by
        simpa only [sub_eq_add_neg, neg_mul] using
          sampleL2_add_le (fun n => b n - (angleCoefficient f n).re)
            (fun n : ℕ => -((n : ℝ) * (angleCoefficient g n).re)) N
      _ = sampleL2 (fun n => b n - (angleCoefficient f n).re) N +
          sampleL2 (fun n => (n : ℝ) * (angleCoefficient g n).re) N := by
        rw [show (fun n : ℕ => -(n : ℝ) * (angleCoefficient g n).re) =
          (fun n : ℕ => -((n : ℝ) * (angleCoefficient g n).re)) by funext n; ring,
          sampleL2_neg]
      _ ≤ _ := by
        gcongr
        simpa only [sub_eq_add_neg, sampleL2_neg] using
          sampleL2_add_le b (fun n => -(angleCoefficient f n).re) N
  have hbound := htriangle.trans <|
    add_le_add (add_le_add (sampleL2_uniform hB hb) (sampleL2_angleCoefficient_le hf N))
      (sampleL2_mul_index.trans <| mul_le_mul_of_nonneg_left
        (sampleL2_angleCoefficient_le hg N) (Nat.cast_nonneg _))
  have hdiv := div_le_div_of_nonneg_right hbound hsNp.le
  have hdivsqrt (x : ℝ) : Real.sqrt x / Real.sqrt (N : ℝ) = Real.sqrt (x / N) :=
    (Real.sqrt_div' x (Nat.cast_nonneg N)).symm
  simpa only [sampleL2_eq_sqrt, add_div, mul_div_cancel_left₀ _ hsNp.ne',
    mul_div_assoc, hdivsqrt] using hdiv

end D5.S3.Weil.ZeroData.CenteredLi
