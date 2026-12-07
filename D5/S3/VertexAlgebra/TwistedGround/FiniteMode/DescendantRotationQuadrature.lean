/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DescendantRotationQuadrature
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/DescendantRotationQuadrature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourier extraction from an independently defined relative angular contour response. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative angular contour response

The response is defined by its angular integral, without a prescribed Fourier expansion.
The positive character extracts the product of the negative-sign coefficient of the first
density and the positive-sign coefficient of the second density. The first density is
periodic; the second need only be continuous on the integration interval.

For angular restrictions of single-valued normalized annular densities this is the angular
form of the contour response with measure `dz / (2 * pi * I * z)`. No original sewing
chart, coupon, or attachment is identified here. The twisted puncture excitation in that
application is exactly `5 / 3`; no heat estimate is asserted by this module.
-/

noncomputable section

open MeasureTheory

namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature

/-- The positive exponential character, with its angular units explicit. -/
def angularCharacter (T : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)) * (x : ℂ))

/-- Normalized angular integration over one positively oriented period. -/
def angularMean (T : ℝ) (f : ℝ → ℂ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ x in (0 : ℝ)..T, f x

/-- Negative-sign Fourier convention: `a_n = mean exp(-2*pi*i*n*x/T) A(x)`. -/
def angularCoefficient (T : ℝ) (A : ℝ → ℂ) (n : ℤ) : ℂ :=
  angularMean T (fun x => angularCharacter T (-n) x * A x)

/-- Relative rotation of the first density, defined independently of all coefficients. -/
def contourResponse (T : ℝ) (A M : ℝ → ℂ) (δ : ℝ) : ℂ :=
  angularMean T (fun θ => A (θ - δ) * M θ)

private lemma continuous_character (T : ℝ) (n : ℤ) :
    Continuous (angularCharacter T n) := by
  unfold angularCharacter
  fun_prop

private lemma periodic_character {T : ℝ} (hT : 0 < T) (n : ℤ) :
    Function.Periodic (angularCharacter T n) T := by
  intro x
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have he : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)) * (T : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hTc]
  simp only [angularCharacter, Complex.ofReal_add, mul_add, Complex.exp_add, he,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma character_shift (T : ℝ) (n : ℤ) (θ δ : ℝ) :
    angularCharacter T n δ =
      angularCharacter T n θ * angularCharacter T (-n) (θ - δ) := by
  simp only [angularCharacter, ← Complex.exp_add, Complex.ofReal_sub, Int.cast_neg]
  congr 1
  ring

private lemma shifted_character_integral {T : ℝ} (hT : 0 < T)
    (A : ℝ → ℂ) (hA : Function.Periodic A T) (n : ℤ) (θ : ℝ) :
    (∫ δ in (0 : ℝ)..T, angularCharacter T n δ * A (θ - δ)) =
      angularCharacter T n θ *
        ∫ x in (0 : ℝ)..T, angularCharacter T (-n) x * A x := by
  have hp : Function.Periodic (fun x => angularCharacter T (-n) x * A x) T :=
    (periodic_character hT (-n)).mul hA
  calc
    _ = ∫ δ in (0 : ℝ)..T, angularCharacter T n θ *
        (angularCharacter T (-n) (θ - δ) * A (θ - δ)) := by
      apply intervalIntegral.integral_congr
      intro δ _
      change angularCharacter T n δ * A (θ - δ) = _
      rw [character_shift T n θ δ]
      ring
    _ = angularCharacter T n θ *
        ∫ x in θ - T..θ, angularCharacter T (-n) x * A x := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa only [sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (a := (0 : ℝ)) (b := T) (fun x => angularCharacter T (-n) x * A x) θ
    _ = _ := by
      congr 1
      simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (θ - T) 0

/-- Exact extraction from the actual double integral. The sign is positive on the response
and negative in `angularCoefficient`. In particular, both periodic continuous densities
satisfy the hypotheses, without any assumption about a Laurent expansion or a chart. -/
theorem contourResponse_fourier {T : ℝ} (hT : 0 < T)
    (A M : ℝ → ℂ) (hA : Continuous A) (hM : Continuous M)
    (hAP : Function.Periodic A T) (n : ℤ) :
    angularMean T (fun δ => angularCharacter T n δ * contourResponse T A M δ) =
      angularCoefficient T A n * angularCoefficient T M (-n) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      angularCharacter T n p.1 * (A (p.2 - p.1) * M p.2)) :=
    ((continuous_character T n).comp continuous_fst).mul
      ((hA.comp (continuous_snd.sub continuous_fst)).mul (hM.comp continuous_snd))
  have hi : IntegrableOn (fun p : ℝ × ℝ =>
      angularCharacter T n p.1 * (A (p.2 - p.1) * M p.2))
      (Set.uIoc 0 T ×ˢ Set.uIoc 0 T) :=
    (ContinuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc) hc.continuousOn).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hs := intervalIntegral_intervalIntegral_swap
    (F := fun δ θ => angularCharacter T n δ * (A (θ - δ) * M θ)) hi
  change (∫ δ in (0 : ℝ)..T, ∫ θ in (0 : ℝ)..T,
      angularCharacter T n δ * (A (θ - δ) * M θ)) =
    ∫ θ in (0 : ℝ)..T, ∫ δ in (0 : ℝ)..T,
      angularCharacter T n δ * (A (θ - δ) * M θ) at hs
  have hfactor :
      (∫ δ in (0 : ℝ)..T, angularCharacter T n δ *
        ∫ θ in (0 : ℝ)..T, A (θ - δ) * M θ) =
      (∫ x in (0 : ℝ)..T, angularCharacter T (-n) x * A x) *
        ∫ θ in (0 : ℝ)..T, angularCharacter T n θ * M θ := by
    calc
      _ = ∫ δ in (0 : ℝ)..T, ∫ θ in (0 : ℝ)..T,
          angularCharacter T n δ * (A (θ - δ) * M θ) := by
        simp_rw [intervalIntegral.integral_const_mul]
      _ = ∫ θ in (0 : ℝ)..T, ∫ δ in (0 : ℝ)..T,
          angularCharacter T n δ * (A (θ - δ) * M θ) := hs
      _ = ∫ θ in (0 : ℝ)..T,
          (∫ x in (0 : ℝ)..T, angularCharacter T (-n) x * A x) *
            (angularCharacter T n θ * M θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        simp_rw [← mul_assoc, intervalIntegral.integral_mul_const,
          shifted_character_integral hT A hAP n]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  simp only [contourResponse, angularCoefficient, angularMean, neg_neg]
  simp_rw [mul_left_comm (angularCharacter T n _) (T : ℂ)⁻¹,
    intervalIntegral.integral_const_mul]
  rw [hfactor]
  ring

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature
