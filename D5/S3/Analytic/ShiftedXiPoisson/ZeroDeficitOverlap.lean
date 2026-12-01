/- GID: D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [D5/S3/Fourier/Concentration/CauchyPairEnergy.cauchy_shift_inner]
   utility: none
   digest: Cauchy overlap bound for two shifted zero deficits. -/

import D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
import D5.S3.Fourier.Concentration.CauchyPairEnergy

/-! A Cauchy inner product controls the overlap of two rescaled zero profiles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap

open MeasureTheory ProbabilityTheory Set
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit (continuous_deficit deficit)
open D5.S3.Fourier.Concentration.CauchyPairEnergy (cauchy_shift_inner)
open scoped NNReal

private theorem scaled_cauchyPDFReal (h : ℝ≥0) (hh : 0 < h) (γ t : ℝ) :
    cauchyPDFReal γ h t =
      (h : ℝ)⁻¹ * cauchyPDFReal (γ / h) 1 (t / h) := by
  have hh' : (0 : ℝ) < h := hh
  rw [cauchyPDFReal_def, cauchyPDFReal_def]
  simp only [NNReal.coe_one, mul_one, one_pow]
  have hden : 0 < (t - γ) ^ 2 + (h : ℝ) ^ 2 := by positivity
  have hdiv : 0 < (t / (h : ℝ) - γ / h) ^ 2 + 1 := by positivity
  field_simp [hh'.ne', hden.ne', hdiv.ne']

private theorem scaled_cauchy_pair (h : ℝ≥0) (hh : 0 < h) (γ η : ℝ) :
    (∫ t : ℝ, cauchyPDFReal γ h t * cauchyPDFReal η h t) =
      2 * (h : ℝ) / (Real.pi * ((γ - η) ^ 2 + 4 * (h : ℝ) ^ 2)) := by
  have hh' : (0 : ℝ) < h := hh
  have hden : 0 < (γ - η) ^ 2 + 4 * (h : ℝ) ^ 2 := by positivity
  have hdiv : 0 < 4 + (γ / (h : ℝ) - η / h) ^ 2 := by positivity
  calc
    _ = (h : ℝ)⁻¹ ^ 2 *
        ∫ t : ℝ, cauchyPDFReal (γ / h) 1 (t / h) *
          cauchyPDFReal (η / h) 1 (t / h) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [scaled_cauchyPDFReal h hh γ t, scaled_cauchyPDFReal h hh η t]
      ring
    _ = (h : ℝ)⁻¹ ^ 2 * ((h : ℝ) *
        ((2 * Real.pi)⁻¹ * (4 / (4 + (γ / h - η / h) ^ 2)))) := by
      rw [show (∫ t : ℝ, cauchyPDFReal (γ / h) 1 (t / h) *
          cauchyPDFReal (η / h) 1 (t / h)) =
          (h : ℝ) * ∫ t : ℝ, cauchyPDFReal (γ / h) 1 t * cauchyPDFReal (η / h) 1 t by
        simpa only [abs_of_pos hh', smul_eq_mul] using
          Measure.integral_comp_div
            (fun t : ℝ => cauchyPDFReal (γ / h) 1 t * cauchyPDFReal (η / h) 1 t)
            (h : ℝ)]
      rw [cauchy_shift_inner]
    _ = _ := by
      field_simp [hh'.ne', hden.ne', hdiv.ne', Real.pi_ne_zero]
      ring

private theorem cauchy_density_bound {h : ℝ≥0} (hh : 0 < h) (γ t : ℝ) :
    ‖cauchyPDFReal γ h t‖ ≤ Real.pi⁻¹ * (h : ℝ)⁻¹ := by
  rw [Real.norm_of_nonneg (cauchyPDF_pos γ hh.ne' t).le,
    cauchyPDFReal_def', NNReal.coe_inv]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((t - γ) / (h : ℝ))]))

private theorem integrable_cauchy_pair {h : ℝ≥0} (hh : 0 < h) (γ η : ℝ) :
    Integrable (fun t : ℝ => cauchyPDFReal γ h t * cauchyPDFReal η h t) :=
  (integrable_cauchyPDFReal γ).mul_bdd
    (stronglyMeasurable_cauchyPDFReal η h).aestronglyMeasurable
    (Filter.Eventually.of_forall (cauchy_density_bound hh η))

private theorem integrable_cauchy_triple {a h : ℝ≥0} (ha : 0 < a) (hh : 0 < h)
    (γ η : ℝ) :
    Integrable (fun t : ℝ => cauchyPDFReal γ h t * cauchyPDFReal η h t * cauchyPDFReal 0 a t) :=
  (integrable_cauchy_pair hh γ η).mul_bdd (stronglyMeasurable_cauchyPDFReal 0 a).aestronglyMeasurable
    (Filter.Eventually.of_forall (cauchy_density_bound ha 0))

private theorem weighted_cauchy_pair_bound {a h : ℝ≥0} (ha : 0 < a) (hh : 0 < h)
    (γ η : ℝ) :
    (∫ t : ℝ, cauchyPDFReal γ h t * cauchyPDFReal η h t * cauchyPDFReal 0 a t) ≤
      (Real.pi⁻¹ * (a : ℝ)⁻¹) *
        (2 * (h : ℝ) / (Real.pi * ((γ - η) ^ 2 + 4 * (h : ℝ) ^ 2))) := by
  rw [← scaled_cauchy_pair h hh γ η, ← integral_const_mul]
  apply integral_mono (integrable_cauchy_triple ha hh γ η)
    ((integrable_cauchy_pair hh γ η).const_mul _)
  intro t
  dsimp only
  rw [mul_comm (Real.pi⁻¹ * (a : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (cauchy_density_bound ha 0 t))
    (mul_nonneg (cauchyPDF_pos γ hh.ne' t).le (cauchyPDF_pos η hh.ne' t).le)

private theorem deficit_le_cauchy {h : ℝ≥0} (hh : 0 < h) (γ t : ℝ) (m : ℕ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ deficit m r ((t - γ) / h) ∧
      deficit m r ((t - γ) / h) ≤
        Real.pi * (m : ℝ) * r * (h : ℝ) * cauchyPDFReal γ h t := by
  let u : ℝ := (t - γ) / h
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hx₀ : 0 ≤ r / (1 + u ^ 2) := div_nonneg hr.1 hd.le
  have hx₁ : r / (1 + u ^ 2) ≤ 1 := (div_le_one hd).2 (by linarith [hr.2, sq_nonneg u])
  have hbase : 0 ≤ 1 - r / (1 + u ^ 2) := sub_nonneg.mpr hx₁
  have hbase' : 1 - r / (1 + u ^ 2) ≤ 1 := sub_le_self _ hx₀
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hbase hbase'), ?_⟩
  have hBernoulli := one_add_mul_sub_le_pow (a := 1 - r / (1 + u ^ 2))
    ((neg_nonpos.mpr zero_le_one).trans hbase) m
  have hh' : (0 : ℝ) < h := hh
  calc
    deficit m r u ≤ (m : ℝ) * (r / (1 + u ^ 2)) := by
      unfold deficit
      linarith only [hBernoulli]
    _ = Real.pi * (m : ℝ) * r * (h : ℝ) * cauchyPDFReal γ h t := by
      rw [cauchyPDFReal_def', NNReal.coe_inv]
      change (m : ℝ) * (r / (1 + u ^ 2)) =
        Real.pi * (m : ℝ) * r * (h : ℝ) * (Real.pi⁻¹ * (h : ℝ)⁻¹ * (1 + u ^ 2)⁻¹)
      calc
        _ = ((m : ℝ) * r) * (1 + u ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_assoc]
        _ = _ := by
          rw [← mul_assoc (Real.pi * (m : ℝ) * r * (h : ℝ))]
          congr 1
          field_simp [Real.pi_ne_zero, hh'.ne']

/-- The weighted overlap of two zero deficits is integrable and has an explicit
Cauchy bound. For fixed distinct centers the bound is of order `h ^ 3`. -/
theorem poisson_deficit_overlap {a h : ℝ≥0} (ha : 0 < a) (hh : 0 < h)
    (γ η : ℝ) (m n : ℕ) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun t : ℝ =>
      deficit m r ((t - γ) / h) * deficit n s ((t - η) / h) * cauchyPDFReal 0 a t) ∧
    (∫ t : ℝ, deficit m r ((t - γ) / h) * deficit n s ((t - η) / h) *
        cauchyPDFReal 0 a t) ≤
      2 * (m : ℝ) * (n : ℝ) * r * s * (h : ℝ) ^ 3 /
        ((a : ℝ) * ((γ - η) ^ 2 + 4 * (h : ℝ) ^ 2)) := by
  let leftScale : ℝ := Real.pi * (m : ℝ) * r * h
  let rightScale : ℝ := Real.pi * (n : ℝ) * s * h
  let loss (t : ℝ) :=
    deficit m r ((t - γ) / h) * deficit n s ((t - η) / h) * cauchyPDFReal 0 a t
  let majorant (t : ℝ) :=
    (leftScale * rightScale) * (cauchyPDFReal γ h t * cauchyPDFReal η h t * cauchyPDFReal 0 a t)
  have hleft : 0 ≤ leftScale := by
    dsimp only [leftScale]
    exact mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m)) hr.1) h.coe_nonneg
  have hright : 0 ≤ rightScale := by
    dsimp only [rightScale]
    exact mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) hs.1) h.coe_nonneg
  have hweight t := (cauchyPDF_pos 0 ha.ne' t).le
  have hleftBound t := deficit_le_cauchy hh γ t m hr
  have hrightBound t := deficit_le_cauchy hh η t n hs
  have hloss t : 0 ≤ loss t :=
    mul_nonneg (mul_nonneg (hleftBound t).1 (hrightBound t).1) (hweight t)
  have hpointwise t : loss t ≤ majorant t := by
    have hleftDensity : 0 ≤ leftScale * cauchyPDFReal γ h t :=
      mul_nonneg hleft (cauchyPDF_pos γ hh.ne' t).le
    calc
      loss t ≤ (leftScale * cauchyPDFReal γ h t) * (rightScale * cauchyPDFReal η h t) *
          cauchyPDFReal 0 a t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hleftBound t).2 (hrightBound t).2 (hrightBound t).1 hleftDensity)
          (hweight t)
      _ = majorant t := by
        dsimp only [majorant]
        ring
  have hmajorant : Integrable majorant := (integrable_cauchy_triple ha hh γ η).const_mul _
  have hm : Continuous (fun t : ℝ => deficit m r ((t - γ) / h)) :=
    (continuous_deficit m r).comp (by fun_prop)
  have hn : Continuous (fun t : ℝ => deficit n s ((t - η) / h)) :=
    (continuous_deficit n s).comp (by fun_prop)
  have hmeasurable : AEStronglyMeasurable loss volume :=
    (hm.mul hn).aestronglyMeasurable.mul (stronglyMeasurable_cauchyPDFReal 0 a).aestronglyMeasurable
  have hintegrable : Integrable loss := hmajorant.mono' hmeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (hloss t)]
      exact hpointwise t)
  refine ⟨hintegrable, (integral_mono hintegrable hmajorant hpointwise).trans ?_⟩
  change (∫ t : ℝ, (leftScale * rightScale) *
    (cauchyPDFReal γ h t * cauchyPDFReal η h t * cauchyPDFReal 0 a t)) ≤ _
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (weighted_cauchy_pair_bound ha hh γ η)
    (mul_nonneg hleft hright)).trans_eq ?_
  have ha' : (0 : ℝ) < a := ha
  have hh' : (0 : ℝ) < h := hh
  have hden : 0 < (γ - η) ^ 2 + 4 * (h : ℝ) ^ 2 := by positivity
  dsimp only [leftScale, rightScale]
  field_simp [Real.pi_ne_zero, ha'.ne', hden.ne']

end D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
