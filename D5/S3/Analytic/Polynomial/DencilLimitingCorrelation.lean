/- GID: D5/S3/Analytic/Polynomial/DencilLimitingCorrelation
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLimitingCorrelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's analytic limiting correlation equals the source-weight integral. -/

module

public import D5.S3.Analytic.Polynomial.DencilLimitingKernel
public import D5.S3.Analytic.Polynomial.DencilNormalizedCorrelation
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dencil's limiting correlation

Beta moments for the limiting binomial coefficients and absolute convergence
identify the analytic correlation with the integral in [equation (20.4)](https://arxiv.org/html/2612.04540v1#S20.E4).
-/

open Set MeasureTheory intervalIntegral Complex Filter
open scoped Topology ComplexConjugate

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

/-- The degree-`n` coefficient of the principal binomial function
`z ↦ (1 - z) ^ (1 + t)`. -/
def limitingCoeff (t : ℝ) (n : ℕ) : ℝ :=
  Ring.multichoose (-(1 + t)) n

private theorem limitingCoeff_succ (t : ℝ) (n : ℕ) :
    limitingCoeff t (n + 1) =
      limitingCoeff t n * (((n : ℝ) - (1 + t)) / (n + 1)) := by
  rw [limitingCoeff, limitingCoeff, multichoose_succ]
  ring

private theorem limitingCoeff_zero (t : ℝ) : limitingCoeff t 0 = 1 := by
  simp [limitingCoeff]

private theorem limitingCoeff_one (t : ℝ) : limitingCoeff t 1 = -(1 + t) := by
  simp [limitingCoeff]

/-- The binomial coefficient at degree `k+2` is the beta moment with
parameters `k+1-t` and `2+t`. -/
theorem limitingCoeff_beta (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    limitingCoeff t (k + 2) =
      (Real.sin (Real.pi * t) / Real.pi) * realBetaIntegral ((k : ℝ) + 1 - t) (2 + t) := by
  have ht₂ : 0 < 2 + t := by positivity
  have hG (a : ℝ) (ha : 0 < a) :
      realBetaIntegral (a + 1) (2 + t) =
        realBetaIntegral a (2 + t) * (a / (a + (2 + t))) := by
    rw [realBetaIntegral_eq_gamma (by positivity) ht₂, realBetaIntegral_eq_gamma ha ht₂,
      Real.Gamma_add_one ha.ne', show a + 1 + (2 + t) = a + (2 + t) + 1 by ring,
      Real.Gamma_add_one (add_pos ha ht₂).ne']
    field_simp [(Real.Gamma_pos_of_pos (add_pos ha ht₂)).ne']
  induction k with
  | zero =>
    have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (mul_lt_of_lt_one_right Real.pi_pos ht₁)
    rw [show 0 + 2 = 1 + 1 by rfl, limitingCoeff_succ, limitingCoeff_one]
    simp only [Nat.cast_one, Nat.cast_zero, zero_add]
    rw [realBetaIntegral_eq_gamma (sub_pos.mpr ht₁) ht₂,
      show 1 - t + (2 + t) = 3 by ring, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, show 2 + t = t + 1 + 1 by ring,
      Real.Gamma_add_one (by positivity : t + 1 ≠ 0), Real.Gamma_add_one ht.ne',
      show Real.Gamma (1 - t) * ((t + 1) * (t * Real.Gamma t)) =
        (t + 1) * t * (Real.Gamma t * Real.Gamma (1 - t)) by ring,
      Real.Gamma_mul_Gamma_one_sub]
    norm_num
    have hsin' : Real.sin (t * Real.pi) ≠ 0 := by simpa [mul_comm] using hsin.ne'
    field_simp [hsin.ne', hsin', Real.pi_ne_zero]
    ring
  | succ k ih =>
    have ha : 0 < (k : ℝ) + 1 - t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show k.succ + 2 = (k + 2) + 1 by omega, limitingCoeff_succ, ih]
    push_cast
    rw [show (k : ℝ) + 1 + 1 - t = ((k : ℝ) + 1 - t) + 1 by ring, hG _ ha]
    ring

private theorem hasSum_limitingCoeff (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (limitingCoeff t n : ℂ) * z ^ n) ((1 - z) ^ (↑(1 + t) : ℂ)) := by
  have hmem : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (↑(1 + t) : ℂ))).hasSum hmem
  simp only [zero_sub, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ← sub_eq_add_neg] at h
  convert h using 1
  ext n
  have hc : Ring.choose (1 + t) n = (-1 : ℝ) ^ n * limitingCoeff t n := by
    simpa only [neg_neg, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
      Int.cast_negOnePow_natCast, smul_eq_mul, limitingCoeff] using
        (Ring.choose_neg' (-(1 + t) : ℝ) n)
  have hsign : (-1 : ℂ) ^ n * (-z) ^ n = z ^ n := by rw [← mul_pow, neg_mul_neg, one_mul]
  rw [← Complex.ofReal_choose, hc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  calc
    _ = (limitingCoeff t n : ℂ) * ((-1 : ℂ) ^ n * (-z) ^ n) := by rw [hsign]
    _ = _ := by ring

private def momentDensity (t s : ℝ) : ℝ :=
  s ^ (-t) * (1 - s) ^ (1 + t)

private theorem momentDensity_nonneg (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ momentDensity t s :=
  mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)

private theorem integral_Ioo_eq_interval (f : ℝ → ℝ) :
    (∫ s in Ioo (0 : ℝ) 1, f s) = ∫ s in 0..1, f s := by
  rw [integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private theorem limitingCoeff_eq_moment (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    limitingCoeff t (k + 2) =
      (Real.sin (Real.pi * t) / Real.pi) * ∫ s in Ioo (0 : ℝ) 1, momentDensity t s * s ^ k := by
  rw [limitingCoeff_beta t ht ht₁, integral_Ioo_eq_interval, realBetaIntegral]
  congr 1
  apply integral_congr_Ioo_of_le zero_le_one
  intro s hs
  dsimp only
  rw [show (k : ℝ) + 1 - t - 1 = -t + k by ring,
    show 2 + t - 1 = 1 + t by ring, Real.rpow_add hs.1, Real.rpow_natCast, momentDensity]
  ring

private theorem momentDensity_div_sq_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    IntegrableOn (fun s : ℝ => momentDensity t s / (1 - s) ^ 2) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (↑(1 - t) : ℂ)) (v := (t : ℂ))
    (by simpa using sub_pos.mpr ht₁) (by simpa using ht)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.norm.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  have hpos : 0 < 1 - s := sub_pos.mpr hs.2
  rw [show (1 : ℂ) - s = (↑(1 - s) : ℂ) by push_cast; rfl,
    show (↑(1 - t) : ℂ) - 1 = (↑(-t) : ℂ) by push_cast; ring,
    show (t : ℂ) - 1 = (↑(t - 1) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hs.1.le, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_nonneg hpos.le _))]
  rw [momentDensity, mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hpos]
  ring_nf

private theorem hasSum_weightedGeometric {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * s ^ k) (1 / (1 - s) ^ 2) := by
  simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
    hasSum_choose_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hs.1.le]; exact hs.2 : ‖s‖ < 1)

private theorem hasSum_integral_weightedGeometric {w f : ℝ → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (hw : Measurable w) (hw₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w s)
    (hwI : IntegrableOn (fun s : ℝ => w s / (1 - s) ^ 2) (Ioo 0 1))
    (hc : ∀ k, ‖c k‖ ≤ C * ((k : ℝ) + 1))
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, HasSum (fun k => s ^ k * c k) (f s)) :
    HasSum (fun k => ∫ s in Ioo (0 : ℝ) 1, w s * (s ^ k * c k))
      (∫ s in Ioo (0 : ℝ) 1, w s * f s) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hsum (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun k : ℕ => (w s * C) * (((k : ℝ) + 1) * s ^ k))
        (C * (w s / (1 - s) ^ 2)) := by
    convert (hasSum_weightedGeometric hs).mul_left (w s * C) using 1
    ring
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun (k : ℕ) s => (w s * C) * (((k : ℝ) + 1) * s ^ k))
  · intro k
    exact (hw.mul ((measurable_id.pow_const k).mul_const (c k))).aestronglyMeasurable
  · intro k
    filter_upwards [hmem] with s hs
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hw₀ _ hs),
      Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
    calc
      w s * (s ^ k * ‖c k‖) ≤ w s * (s ^ k * (C * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc k) (pow_nonneg hs.1.le _))
          (hw₀ _ hs)
      _ = _ := by ring
  · exact hmem.mono fun s hs => (hsum s hs).summable
  · exact (hwI.const_mul C).congr (hmem.mono fun s hs => (hsum s hs).tsum_eq.symm)
  · exact hmem.mono fun s hs => (hf s hs).mul_left (w s)

/-- The first differentiated binomial series is absolutely summable on the unit
circle. The beta majorant has exponents `-t` and `t-1` at the endpoints. -/
theorem summable_weighted_limitingCoeff (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * limitingCoeff t (k + 2)) := by
  have h := hasSum_integral_weightedGeometric (w := momentDensity t)
    (c := fun k => (k : ℝ) + 1) (C := 1) (by unfold momentDensity; fun_prop)
    (fun _ => momentDensity_nonneg t) (momentDensity_div_sq_integrable ht ht₁)
    (fun k => by rw [Real.norm_of_nonneg (by positivity), one_mul])
    (fun s hs => by simpa only [mul_comm] using hasSum_weightedGeometric hs)
  have hsum := (h.mul_left (Real.sin (Real.pi * t) / Real.pi)).summable
  convert hsum using 1
  ext k
  rw [limitingCoeff_eq_moment t ht ht₁, mul_left_comm,
    ← MeasureTheory.integral_const_mul]
  congr 2
  ext s
  ring

private theorem hasSum_limitingCoeff_tail (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    HasSum (fun k : ℕ => (limitingCoeff t (k + 2) : ℂ) * z ^ (k + 1))
      (((1 - z) ^ (↑(1 + t) : ℂ) - 1) / z + (↑(1 + t) : ℂ)) := by
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_limitingCoeff t hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, limitingCoeff_zero, limitingCoeff_one,
    ofReal_one, ofReal_neg, pow_zero, pow_one, zero_add, one_mul] at h
  convert h.mul_left z⁻¹ using 1
  · ext k
    rw [pow_succ, pow_add]
    field_simp
  · field_simp
    ring

private theorem hasSum_limitingCoeff_weight (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => limitingCoeff t (k + 2) * s ^ (k + 1))
      ((1 + t) - (1 - (1 - s) ^ (1 + t)) / s) := by
  have h := hasSum_limitingCoeff_tail t (z := (s : ℂ))
    (by simpa [Real.norm_of_nonneg hs.1.le] using hs.2) (ofReal_ne_zero.mpr hs.1.ne')
  have hc : (1 - (s : ℂ)) ^ (↑(1 + t) : ℂ) = ↑((1 - s) ^ (1 + t)) := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_cpow (sub_nonneg.mpr hs.2.le)]
  rw [hc, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ← ofReal_add] at h
  convert Complex.hasSum_re h using 1
  · ext k
    rw [← ofReal_pow, ← ofReal_mul, ofReal_re]
  · rw [ofReal_re]
    ring

private theorem limitingCoeff_nonneg (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    0 ≤ limitingCoeff t (k + 2) := by
  rw [limitingCoeff_eq_moment t ht ht₁]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
    (mul_lt_of_lt_one_right Real.pi_pos ht₁)
  refine mul_nonneg (div_nonneg hsin.le Real.pi_pos.le) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with s hs
  exact mul_nonneg (momentDensity_nonneg t hs) (pow_nonneg hs.1.le _)

private theorem summable_limitingCoeff_tail (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    Summable (fun k : ℕ => limitingCoeff t (k + 2)) := by
  apply (summable_weighted_limitingCoeff t ht ht₁).of_nonneg_of_le
    (limitingCoeff_nonneg t ht ht₁)
  intro k
  exact le_mul_of_one_le_left (limitingCoeff_nonneg t ht ht₁ k)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)

/-- The signed lag at distance `k+1) in the binomial correlation. -/
def limitingLag (t : ℝ) (k : ℕ) : ℝ :=
  (1 + t) * limitingCoeff t (k + 2) -
    ∑' j : ℕ, limitingCoeff t (j + 2) * limitingCoeff t (j + k + 3)

private theorem limitingBetaWeight_eq (t s : ℝ) :
    limitingBetaWeight t s = momentDensity t s * ((1 - (1 - s) ^ (1 + t)) / s) := rfl

private theorem weightedDensity_integrable {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ)
    (hC : ∀ s ∈ Ioo (0 : ℝ) 1, ‖w s‖ ≤ C) :
    IntegrableOn (fun s : ℝ => momentDensity t s / (1 - s) ^ 2 * w s) (Ioo 0 1) := by
  apply ((momentDensity_div_sq_integrable ht ht₁).mul_const C).mono'
    (((by unfold momentDensity; fun_prop :
      Measurable (fun s : ℝ => momentDensity t s / (1 - s) ^ 2)).mul hw).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with s hs
  have h₀ : 0 ≤ momentDensity t s / (1 - s) ^ 2 :=
    div_nonneg (momentDensity_nonneg t hs) (sq_nonneg _)
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_left (hC s hs) h₀

/-- Substituting the beta moments into the signed lag yields the weight of
equation (20.4) times the power `s^k`. -/
theorem limitingLag_eq_moment (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (k : ℕ) :
    limitingLag t k =
      (Real.sin (Real.pi * t) / Real.pi) *
        ∫ s in 0..1, limitingBetaWeight t s * s ^ k := by
  let w := fun s : ℝ => momentDensity t s * s ^ (k + 1)
  have hw : Measurable w := by dsimp [w, momentDensity]; fun_prop
  have hw₀ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ w s :=
    mul_nonneg (momentDensity_nonneg t hs) (pow_nonneg hs.1.le _)
  have hwI : IntegrableOn (fun s : ℝ => w s / (1 - s) ^ 2) (Ioo 0 1) := by
    simpa only [w, mul_div_right_comm] using weightedDensity_integrable ht ht₁
      (fun s => s ^ (k + 1)) (measurable_id.pow_const _) 1 (fun s hs => by
        rw [Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
        exact pow_le_one₀ hs.1.le hs.2.le)
  let q := fun j : ℕ => limitingCoeff t (j + 2)
  let B := ∑' j : ℕ, q j
  have hq (j : ℕ) : ‖q j‖ ≤ B * ((j : ℝ) + 1) := by
    have hnonneg := limitingCoeff_nonneg t ht ht₁
    rw [Real.norm_of_nonneg (hnonneg j)]
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ((summable_limitingCoeff_tail t ht ht₁).le_tsum j
      (fun i _ => hnonneg i)).trans (le_mul_of_one_le_right (tsum_nonneg hnonneg) hj)
  let S := fun s : ℝ => (1 + t) - (1 - (1 - s) ^ (1 + t)) / s
  have hsum := hasSum_integral_weightedGeometric hw hw₀ hwI hq (f := fun s => S s / s)
    (fun s hs => by
      convert (hasSum_limitingCoeff_weight t hs).mul_left s⁻¹ using 1
      · ext j
        dsimp only [q]
        rw [pow_succ]
        field_simp [hs.1.ne']
      · simp only [S, div_eq_mul_inv, mul_comm])
  let A := Real.sin (Real.pi * t) / Real.pi
  have hc := (hsum.mul_left A).tsum_eq
  have hterm (j : ℕ) :
      A * (∫ s in Ioo (0 : ℝ) 1, w s * (s ^ j * q j)) =
        q j * limitingCoeff t (j + k + 3) := by
    rw [show j + k + 3 = (j + (k + 1)) + 2 by omega, limitingCoeff_eq_moment t ht ht₁,
      show Real.sin (Real.pi * t) / Real.pi = A from rfl,
      mul_left_comm (q j) A, ← MeasureTheory.integral_const_mul (q j)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    dsimp only [w]
    rw [pow_add]
    ring
  simp_rw [hterm] at hc
  rw [limitingLag]
  change (1 + t) * limitingCoeff t (k + 2) - (∑' j, q j * limitingCoeff t (j + k + 3)) = _
  rw [limitingCoeff_eq_moment t ht ht₁, hc, mul_left_comm (1 + t), ← mul_sub,
    ← MeasureTheory.integral_const_mul, ← integral_Ioo_eq_interval]
  congr 1
  rw [← MeasureTheory.integral_sub]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [w, S]
    rw [limitingBetaWeight_eq, pow_succ]
    field_simp [hs.1.ne']
    ring
  · have hM : IntegrableOn (fun s : ℝ => momentDensity t s * s ^ k) (Ioo 0 1) := by
      apply (momentDensity_div_sq_integrable ht ht₁).mono'
        (by unfold momentDensity; fun_prop)
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (momentDensity_nonneg t hs) (pow_nonneg hs.1.le _))]
      have h₁ : s ^ k ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
      have h₂ : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      exact (mul_le_of_le_one_right (momentDensity_nonneg t hs) h₁).trans
        (le_div_self (momentDensity_nonneg t hs) (pow_pos (sub_pos.mpr hs.2) 2) h₂)
    exact hM.const_mul _
  · apply (weightedDensity_integrable ht ht₁
      (fun s => (1 - s) ^ 2 * s ^ k * S s) (by dsimp [S]; fun_prop) (1 + t) ?_).congr
    · filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with s hs
      have h₁ : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      dsimp only [w]
      rw [pow_succ]
      field_simp [hs.1.ne', h₁]
      rw [pow_succ]
      ring
    · intro s hs
      have hS₀ : 0 ≤ S s := by
        dsimp [S]
        rw [← (hasSum_limitingCoeff_weight t hs).tsum_eq]
        exact tsum_nonneg fun j => mul_nonneg (limitingCoeff_nonneg t ht ht₁ j)
          (pow_nonneg hs.1.le _)
      have hS₁ : S s ≤ 1 + t := by
        apply sub_le_self
        exact div_nonneg (sub_nonneg.mpr
          (Real.rpow_le_one (by linarith [hs.2]) (by linarith [hs.1]) (by positivity))) hs.1.le
      have hsq : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      have hp₀ : 0 ≤ s ^ k := pow_nonneg hs.1.le _
      have hp : s ^ k ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hs.1.le _)) hS₀)]
      calc
        (1 - s) ^ 2 * s ^ k * S s ≤ 1 * 1 * (1 + t) := by gcongr
        _ = _ := by ring

private theorem betaRatio_bounds (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (1 - (1 - s) ^ (1 + t)) / s ∧ (1 - (1 - s) ^ (1 + t)) / s ≤ 1 + t := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one (by linarith [hs.2]) (by linarith [hs.1]) (by positivity))) hs.1.le
  · have h : 0 ≤ ∑' k : ℕ, limitingCoeff t (k + 2) * s ^ (k + 1) := tsum_nonneg
      (fun k => mul_nonneg (limitingCoeff_nonneg t ht ht₁ k) (pow_nonneg hs.1.le _))
    rw [(hasSum_limitingCoeff_weight t hs).tsum_eq] at h
    linarith

private theorem limitingBetaWeight_div_sq_integrable (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    IntegrableOn (fun s : ℝ => limitingBetaWeight t s / (1 - s) ^ 2) (Ioo 0 1) := by
  simpa only [limitingBetaWeight_eq, mul_div_right_comm] using weightedDensity_integrable ht ht₁
    (fun s => (1 - (1 - s) ^ (1 + t)) / s) (by fun_prop) (1 + t) fun s hs => by
      rw [Real.norm_of_nonneg (betaRatio_bounds t ht ht₁ hs).1]
      exact (betaRatio_bounds t ht ht₁ hs).2

private theorem chebyshev_norm_le {θ : ℝ} (hθ : Real.sin θ ≠ 0) (k : ℕ) :
    ‖(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)‖ ≤ ‖Real.sin θ‖⁻¹ := by
  have hU : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) := by
    exact_mod_cast (Polynomial.Chebyshev.U_real_cos (n := (k : ℤ)) (θ := θ))
  rw [← one_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hθ)).2
  rw [← norm_mul, hU, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- The signed binomial lag series for an interior angle sums to (20.4)
after dividing by the source normalization `t (1+t)^2`. -/
theorem hasSum_limitingLag (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * limitingLag t k *
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) / (t * (1 + t) ^ 2))
      (limitingCorrelationIntegral t (Real.cos θ)) := by
  let c := fun k : ℕ => ((k : ℝ) + 1) *
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)
  have hc (k : ℕ) : ‖c k‖ ≤ ‖Real.sin θ‖⁻¹ * ((k : ℝ) + 1) := by
    dsimp only [c]
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_comm ‖Real.sin θ‖⁻¹]
    exact mul_le_mul_of_nonneg_left (chebyshev_norm_le hθ k) (by positivity)
  have h := hasSum_integral_weightedGeometric (w := limitingBetaWeight t)
    (by unfold limitingBetaWeight; fun_prop)
    (fun s hs => mul_nonneg (momentDensity_nonneg t hs) (betaRatio_bounds t ht ht₁ hs).1)
    (limitingBetaWeight_div_sq_integrable t ht ht₁) hc
    (fun s hs => by
      convert hasSum_limitingKernel hs.1.le hs.2 hθ using 1
      ext k
      dsimp only [c]
      ring)
  have h' := (h.mul_left (Real.sin (Real.pi * t) / Real.pi)).div_const (t * (1 + t) ^ 2)
  convert h' using 1
  · ext k
    rw [limitingLag_eq_moment t ht ht₁, ← integral_Ioo_eq_interval]
    congr 1
    rw [show ((k : ℝ) + 1) * (Real.sin (Real.pi * t) / Real.pi *
        ∫ s in Ioo (0 : ℝ) 1, limitingBetaWeight t s * s ^ k) *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) =
      (Real.sin (Real.pi * t) / Real.pi) *
        (c k * ∫ s in Ioo (0 : ℝ) 1, limitingBetaWeight t s * s ^ k) by dsimp [c]; ring,
      ← MeasureTheory.integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    ring
  · rw [limitingCorrelationIntegral, integral_Ioo_eq_interval]
    field_simp

private theorem summable_limitingCoeff_deriv_bound (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * |limitingCoeff t (k + 1)|) := by
  apply (summable_nat_add_iff 1).1
  have h := (summable_weighted_limitingCoeff t ht ht₁).add
    (summable_limitingCoeff_tail t ht ht₁)
  convert h using 1
  ext k
  rw [abs_of_nonneg (limitingCoeff_nonneg t ht ht₁ k)]
  push_cast
  ring

private theorem limitingCoeff_deriv (t : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * limitingCoeff t (k + 1) = -(1 + t) * limitingCoeff (t - 1) k := by
  induction k with
  | zero => simp [limitingCoeff_zero, limitingCoeff_one]
  | succ k ih =>
    rw [limitingCoeff_succ t (k + 1), limitingCoeff_succ (t - 1) k]
    push_cast
    rw [show (k : ℝ) + 1 - (1 + t) = k - t by ring,
      show (k : ℝ) - (1 + (t - 1)) = k - t by ring, ← mul_assoc (-(1 + t)), ← ih]
    field_simp

private theorem hasSum_cpow_closedBall {c : ℝ} (hc : 0 < 1 + c) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖))
    (hseries : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k => a k * z ^ k) ((1 - z) ^ (↑(1 + c) : ℂ))) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => a k * z ^ k) ((1 - z) ^ (↑(1 + c) : ℂ)) := by
  let B := Metric.closedBall (0 : ℂ) 1
  have hbnd (k : ℕ) (w : ℂ) (hw : w ∈ B) : ‖a k * w ^ k‖ ≤ ‖a k‖ := by
    have hw' : ‖w‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hw
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw')
  have hEq : EqOn (fun w : ℂ => ∑' k, a k * w ^ k)
      (fun w : ℂ => (1 - w) ^ (↑(1 + c) : ℂ)) (Metric.ball 0 1) := by
    intro w hw
    exact (hseries w (by simpa [Metric.mem_ball, dist_eq_norm] using hw)).tsum_eq
  have hCont : ContinuousOn (fun w : ℂ => (1 - w) ^ (↑(1 + c) : ℂ)) B := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hw
    refine ((Complex.continuousAt_cpow_const_of_re_pos (w := (↑(1 + c) : ℂ))
      ?_ (by simpa using hc)).comp
      (show ContinuousAt (fun v : ℂ => 1 - v) w by fun_prop)).continuousWithinAt
    left
    simpa only [sub_re, one_re, sub_nonneg] using (Complex.re_le_norm w).trans hw'
  have hz' : z ∈ B := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hz
  have h := hEq.of_subset_closure (continuousOn_tsum (fun _ => by fun_prop) ha hbnd) hCont
    Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  have hev := h hz'
  dsimp only at hev
  rw [← hev]
  exact (Summable.of_norm_bounded ha (fun k => hbnd k z hz')).hasSum

/-- The termwise first derivative of the binomial series represents the
principal power of exponent `t` throughout the closed unit disk. -/
theorem hasSum_limitingCoeff_derivative (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ => ((k : ℂ) + 1) * (limitingCoeff t (k + 1) : ℂ) * z ^ k)
      (-(↑(1 + t) : ℂ) * (1 - z) ^ (t : ℂ)) := by
  have hbound := summable_limitingCoeff_deriv_bound t ht ht₁
  have habs : Summable (fun k => ‖(limitingCoeff (t - 1) k : ℂ)‖) := by
    have hm := hbound.mul_left (1 + t)⁻¹
    convert hm using 1
    ext k
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg hk, ← abs_mul, limitingCoeff_deriv,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + t)]
    field_simp
  have h := hasSum_cpow_closedBall (c := t - 1) (by linarith) habs
    (fun _ hw => hasSum_limitingCoeff (t - 1) hw) hz
  have hc : 1 + (t - 1) = t := by ring
  rw [hc] at h
  convert h.mul_left (-(↑(1 + t) : ℂ)) using 1
  ext k
  have hk := congrArg (fun r : ℝ => (r : ℂ)) (limitingCoeff_deriv t k)
  push_cast at hk
  rw [← mul_assoc, ofReal_add, ofReal_one, ← hk]

private def upperLagEquiv : ℕ × ℕ ≃ {p : ℕ × ℕ // p.2 < p.1} where
  toFun p := ⟨(p.2 + p.1 + 1, p.2), by omega⟩
  invFun p := (p.1.1 - p.1.2 - 1, p.1.2)
  left_inv p := by
    apply Prod.ext
    · dsimp
      omega
    · rfl
  right_inv p := by
    apply Subtype.ext
    have h := p.property
    apply Prod.ext
    · dsimp
      omega
    · rfl

private theorem tsum_pair_by_lag {f : ℕ × ℕ → ℝ} (hf : Summable f)
    (hdiag : ∀ j, f (j, j) = 0) :
    (∑' p, f p) = ∑' k : ℕ, ∑' j : ℕ, (f (j + k + 1, j) + f (j, j + k + 1)) := by
  classical
  let S : Set (ℕ × ℕ) := {p | p.2 < p.1}
  let T : Set (ℕ × ℕ) := {p | p.1 < p.2}
  let swap := Equiv.prodComm ℕ ℕ
  have hswap : Summable (f ∘ swap) := swap.summable_iff.mpr hf
  have hsum : Summable (fun p : ℕ × ℕ => f p + f (swap p)) := hf.add hswap
  have hupper : Summable (fun p : ℕ × ℕ => f (p.2 + p.1 + 1, p.2) +
      f (p.2, p.2 + p.1 + 1)) :=
    upperLagEquiv.summable_iff.mpr (hsum.subtype fun p : ℕ × ℕ => p.2 < p.1)
  have hscaled : ∀ p : ℕ × ℕ, S.indicator (fun p => f (swap p)) p =
      T.indicator f (swap p) := by
    intro p
    by_cases h : p.2 < p.1 <;> simp [S, T, swap, Set.indicator, h]
  have hcompl : ∀ p : ℕ × ℕ, Sᶜ.indicator f p = T.indicator f p := by
    rintro ⟨i,j⟩
    by_cases h : i = j
    · subst i
      simp [S, T, hdiag]
    · have : ¬j < i ↔ i < j := by omega
      simp [S, T, Set.indicator, this]
  rw [← hf.tsum_subtype_add_tsum_subtype_compl S, ← hupper.tsum_prod]
  change _ = ∑' p, (fun q : ↥S => f q.1 + f (swap q.1)) (upperLagEquiv p)
  rw [upperLagEquiv.tsum_eq (fun q : ↥S => f q.1 + f (swap q.1))]
  have ha : Summable (fun q : ↥S => f q.1) := hf.subtype (· ∈ S)
  have hb : Summable (fun q : ↥S => f (swap q.1)) := hswap.subtype (· ∈ S)
  change _ = (∑' q : ↥S, (f q.1 + f (swap q.1)))
  rw [ha.tsum_add hb]
  congr 1
  simp only [tsum_subtype]
  calc
    _ = ∑' p : ℕ × ℕ, T.indicator f p := tsum_congr hcompl
    _ = ∑' p : ℕ × ℕ, T.indicator f (swap p) := (swap.tsum_eq _).symm
    _ = ∑' p : ℕ × ℕ, S.indicator (fun p => f (swap p)) p :=
      tsum_congr (fun p => (hscaled p).symm)
    _ = _ := (tsum_subtype S (fun p => f (swap p))).symm

private theorem exp_pow_pair_im (θ : ℝ) (i j : ℕ) :
    let z := exp ((θ : ℂ) * I)
    (z ^ (i + 1) * conj (z ^ (j + 1))).im = Real.sin (((i : ℝ) - j) * θ) := by
  dsimp only
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_conj, ← exp_add]
  have h : ((↑(i + 1) : ℂ) * ((θ : ℂ) * I) +
      conj ((↑(j + 1) : ℂ) * ((θ : ℂ) * I))) =
      (↑(((i : ℝ) - j) * θ) : ℂ) * I := by
    push_cast
    simp only [map_mul, map_add, map_one, conj_ofReal, ← ofReal_natCast, conj_I]
    push_cast
    ring
  rw [h, exp_ofReal_mul_I_im]

private theorem im_binomial_product (c : ℕ → ℝ) (θ : ℝ)
    (hc : Summable (fun k : ℕ => |c k|))
    (hd : Summable (fun k : ℕ => ((k : ℝ) + 1) * |c k|)) :
    let z := exp ((θ : ℂ) * I)
    (((∑' k : ℕ, (↑(((k : ℝ) + 1) * c k) : ℂ) * z ^ (k + 1))) *
      ∑' k : ℕ, conj ((c k : ℂ) * z ^ (k + 1))).im =
      ∑' k : ℕ, (((k : ℝ) + 1) * Real.sin (((k : ℝ) + 1) * θ)) *
        ∑' j : ℕ, c (j + k + 1) * c j := by
  dsimp only
  let z := exp ((θ : ℂ) * I)
  let f := fun k : ℕ => (↑(((k : ℝ) + 1) * c k) : ℂ) * z ^ (k + 1)
  let g := fun k : ℕ => conj ((c k : ℂ) * z ^ (k + 1))
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I θ
  have hf : Summable (fun k => ‖f k‖) := by
    refine hd.congr fun k => ?_
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [show ‖f k‖ = ‖(↑(((k : ℝ) + 1) * c k) : ℂ)‖ * ‖z‖ ^ (k + 1) by
      dsimp [f]; rw [norm_mul, norm_pow],
      hz, one_pow, mul_one, norm_real, norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs]
  have hg : Summable (fun k => ‖g k‖) := by
    simpa [g, norm_mul, norm_pow, hz, norm_real, Real.norm_eq_abs] using hc
  let p := fun ij : ℕ × ℕ => (f ij.1 * g ij.2).im
  have hp : Summable p :=
    (Complex.hasSum_im (summable_mul_of_summable_norm hf hg).hasSum).summable
  have hpval (i j : ℕ) : p (i,j) =
      ((i : ℝ) + 1) * c i * c j * Real.sin (((i : ℝ) - j) * θ) := by
    dsimp [p, f, g]
    rw [map_mul, conj_ofReal, mul_mul_mul_comm, ← ofReal_mul, im_ofReal_mul,
      exp_pow_pair_im]
  change ((∑' k, f k) * ∑' k, g k).im = _
  rw [tsum_mul_tsum_of_summable_norm hf hg,
    ← (Complex.hasSum_im (summable_mul_of_summable_norm hf hg).hasSum).tsum_eq]
  change (∑' ij, p ij) = _
  rw [tsum_pair_by_lag hp (fun j => by simp [hpval])]
  apply tsum_congr
  intro k
  have hpair (j : ℕ) : p (j + k + 1, j) + p (j, j + k + 1) =
      (((k : ℝ) + 1) * Real.sin (((k : ℝ) + 1) * θ)) * (c (j + k + 1) * c j) := by
    rw [hpval, hpval]
    push_cast
    rw [show (j : ℝ) + k + 1 - j = (k : ℝ) + 1 by ring,
      show (j : ℝ) - (j + k + 1) = -((k : ℝ) + 1) by ring, neg_mul, Real.sin_neg]
    ring
  simp_rw [hpair, tsum_mul_left]

private theorem summable_limitingCoeff_abs (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    Summable (fun k : ℕ => |limitingCoeff t k|) := by
  apply (summable_nat_add_iff 2).1
  simpa only [abs_of_nonneg (limitingCoeff_nonneg t ht ht₁ _)] using
    summable_limitingCoeff_tail t ht ht₁

/-- The analytic correlation of `P(z)=(1-z)^(1+t)` on the unit circle, with
the source's negative sign and normalization. -/
def analyticLimitingCorrelation (t θ : ℝ) : ℝ :=
  let z := exp ((θ : ℂ) * I)
  let F := (1 - z) ^ (↑(1 + t) : ℂ) - 1
  let F' := -(↑(1 + t) : ℂ) * (1 - z) ^ (t : ℂ)
  (-(z * F' * conj F).im) / ((t * (1 + t) ^ 2) * Real.sin θ)

set_option maxHeartbeats 600000 in
-- The absolute-series rearrangement elaborates several nested sums.
/-- Equation (20.4) for the principal binomial function at any angle with
nonzero sine. In the source coordinates `θ = π-u`, its argument is
`cos θ = -cos u`. -/
theorem analyticLimitingCorrelation_eq_integral (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    analyticLimitingCorrelation t θ = limitingCorrelationIntegral t (Real.cos θ) := by
  let z := exp ((θ : ℂ) * I)
  let c := fun k : ℕ => limitingCoeff t (k + 1)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I θ
  have hc : Summable (fun k => |c k|) :=
    (summable_nat_add_iff 1).2 (summable_limitingCoeff_abs t ht ht₁)
  have hd : Summable (fun k : ℕ => ((k : ℝ) + 1) * |c k|) :=
    summable_limitingCoeff_deriv_bound t ht ht₁
  have hP := hasSum_cpow_closedBall (c := t) (by positivity)
    (a := fun k => (limitingCoeff t k : ℂ))
    (by simpa only [norm_real, Real.norm_eq_abs] using summable_limitingCoeff_abs t ht ht₁)
    (fun _ hw => hasSum_limitingCoeff t hw) hz.le
  have hF := (hasSum_nat_add_iff' 1).2 hP
  simp only [Finset.sum_range_one, limitingCoeff_zero, ofReal_one, pow_zero, mul_one] at hF
  have hconj : HasSum (fun k : ℕ => conj ((c k : ℂ) * z ^ (k + 1)))
      (conj ((1 - z) ^ (↑(1 + t) : ℂ) - 1)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hF
  have hderiv := (hasSum_limitingCoeff_derivative t ht ht₁ hz.le).mul_left z
  have hD (k : ℕ) : z * (((k : ℂ) + 1) * (c k : ℂ) * z ^ k) =
      (↑(((k : ℝ) + 1) * c k) : ℂ) * z ^ (k + 1) := by
    rw [ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one, pow_succ]
    ring
  have hderiv' : HasSum (fun k : ℕ => (↑(((k : ℝ) + 1) * c k) : ℂ) * z ^ (k + 1))
      (z * (-(↑(1 + t) : ℂ) * (1 - z) ^ (t : ℂ))) :=
    by
      convert hderiv using 1
      ext k
      exact (hD k).symm
  have hprod := im_binomial_product c θ hc hd
  change (((∑' k : ℕ, (↑(((k : ℝ) + 1) * c k) : ℂ) * z ^ (k + 1))) *
      ∑' k : ℕ, conj ((c k : ℂ) * z ^ (k + 1))).im = _ at hprod
  rw [hderiv'.tsum_eq, hconj.tsum_eq] at hprod
  have hLag (k : ℕ) : (∑' j : ℕ, c (j + k + 1) * c j) = -limitingLag t k := by
    let B := ∑' j, |c j|
    have hsum : Summable (fun j : ℕ => c (j + k + 1) * c j) := by
      apply Summable.of_norm_bounded (hc.mul_left B)
      intro j
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc.le_tsum _ (fun i _ => abs_nonneg (c i)))
        (abs_nonneg _)
    rw [hsum.tsum_eq_zero_add, limitingLag]
    have heq (j : ℕ) : c (j + 1 + k + 1) * c (j + 1) =
        limitingCoeff t (j + 2) * limitingCoeff t (j + k + 3) := by
      change limitingCoeff t (j + 1 + k + 1 + 1) * limitingCoeff t (j + 1 + 1) = _
      rw [show j + 1 + k + 1 + 1 = j + k + 3 by omega, mul_comm]
    simp_rw [heq]
    change limitingCoeff t (0 + k + 1 + 1) * limitingCoeff t 1 + _ = _
    rw [zero_add, limitingCoeff_one, show k + 1 + 1 = k + 2 by omega]
    ring
  simp_rw [hLag] at hprod
  have hU (k : ℕ) : Real.sin (((k : ℝ) + 1) * θ) =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ := by
    symm
    exact_mod_cast (Polynomial.Chebyshev.U_real_cos (n := (k : ℤ)) (θ := θ))
  have hsum := ((hasSum_limitingLag t ht ht₁ hθ).mul_left
    ((t * (1 + t) ^ 2) * Real.sin θ)).neg
  have hterm (k : ℕ) :
      -(((t * (1 + t) ^ 2) * Real.sin θ) * (((k : ℝ) + 1) * limitingLag t k *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) / (t * (1 + t) ^ 2))) =
      (((k : ℝ) + 1) * Real.sin (((k : ℝ) + 1) * θ)) * -limitingLag t k := by
    rw [hU]
    field_simp
  simp_rw [hterm] at hsum
  rw [hsum.tsum_eq] at hprod
  unfold analyticLimitingCorrelation
  dsimp only
  change -(z * (-(↑(1 + t) : ℂ) * (1 - z) ^ (t : ℂ)) *
    conj ((1 - z) ^ (↑(1 + t) : ℂ) - 1)).im / _ = _
  rw [hprod, neg_neg]
  field_simp

private theorem continuousAt_limitingCorrelationIntegral (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    ContinuousAt (limitingCorrelationIntegral t) (-1) := by
  unfold limitingCorrelationIntegral
  apply ContinuousAt.const_mul
  have hmem : ∀ᵐ s : ℝ, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with s hs
    exact hs.mpr
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun s => ‖limitingBetaWeight t s‖)
  · exact Eventually.of_forall fun x => (by unfold limitingBetaWeight limitingKernel; fun_prop)
  · filter_upwards [gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    filter_upwards [hmem] with s hs hs'
    have hsI := hs hs'
    have hden : 1 ≤ 1 - 2 * s * x + s ^ 2 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hsI.1.le hx.le, sq_nonneg s]
    have hnonneg : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hsI.1.le hsI.2.le)
    have hK : ‖limitingKernel s x‖ ≤ 1 := by
      unfold limitingKernel
      rw [Real.norm_of_nonneg (div_nonneg hnonneg (sq_nonneg _)), div_le_one
        (pow_pos (by linarith : 0 < 1 - 2 * s * x + s ^ 2) 2)]
      have hs2 : 1 ≤ (1 - 2 * s * x + s ^ 2) ^ 2 := one_le_pow₀ hden
      linarith [sq_nonneg s]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hK
  · exact (limitingBetaWeight_intervalIntegrable ht ht₁).norm
  · filter_upwards [hmem] with s hs hs'
    have hden : 1 - 2 * s * (-1) + s ^ 2 ≠ 0 := by
      nlinarith only [(hs hs').1, sq_nonneg s]
    unfold limitingKernel
    have hD : ContinuousAt (fun x : ℝ => (1 - 2 * s * x + s ^ 2) ^ 2) (-1) := by fun_prop
    exact (continuousAt_const.div hD (pow_ne_zero 2 hden)).const_mul _

/-- At the source endpoint `u=0` (`x=-1`), the angular quotient has a
removable singularity with value given by the same integral. -/
theorem tendsto_analyticLimitingCorrelation_endpoint (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun u : ℝ => analyticLimitingCorrelation t (Real.pi - u))
      (𝓝[≠] 0) (𝓝 (limitingCorrelationIntegral t (-1))) := by
  have hcos : Tendsto (fun u : ℝ => -Real.cos u) (𝓝[≠] 0) (𝓝 (-1)) := by
    have h : ContinuousAt (fun u : ℝ => -Real.cos u) 0 := Real.continuous_cos.neg.continuousAt
    simpa only [Real.cos_zero, neg_one_mul] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  refine ((continuousAt_limitingCorrelationIntegral t ht ht₁).tendsto.comp hcos).congr' ?_
  have hlt : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  have hne : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hlt, hne] with u hu hne'
  have hsin : Real.sin (Real.pi - u) ≠ 0 := by
    rwa [Real.sin_pi_sub, ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt hu.1 hu.2]
  rw [analyticLimitingCorrelation_eq_integral t ht ht₁ hsin, Real.cos_pi_sub]
  rfl

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
