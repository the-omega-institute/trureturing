/- GID: D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport
   generality: I
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport
   mirror-E: none(waiver:all-order-analytic-transport)
   anchors: []
   utility: none
   digest: The actual theta Fourier moments obey the backward heat equation at every complex time and order. -/

import D5.S3.Analytic.Fourier.XiThetaTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! All-order moment transport for the full, unnormalized theta heat transform. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport

open MeasureTheory Filter Complex
open scoped Topology
open D5.S3.Zeros.Jensen.NormalizedJensenDegreeLowering
open D5.S3.Zeros.Jensen.SourceThetaMomentBounds
open D5.S3.Analytic.Fourier.XiThetaTransform
open D5.S3.Zeros.CompletedZeta

private def envelopeExponent (A : ℝ) : ℝ := (A + 1) ^ 2 / 4 + 81 / 16

private theorem theta_exponent_bound (A m t : ℝ) (hm : 1 ≤ m) (ht : 0 ≤ t) :
    9 * t / 2 - Real.pi * m ^ 2 * Real.exp (2 * t) ≤
      -Real.pi * m ^ 2 / 2 + envelopeExponent A - A * t ^ 2 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have he : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hsplit : (m ^ 2 + Real.exp (2 * t)) / 2 ≤
      m ^ 2 * Real.exp (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr he)]
  have hfour := Real.pow_div_factorial_le_exp (show 0 ≤ 2 * t by linarith) 4
  norm_num only [Nat.factorial] at hfour
  have hpi := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three)
    (Real.exp_pos (2 * t)).le
  have hquart : t ^ 4 ≤ Real.pi * Real.exp (2 * t) / 2 := by
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hsplit Real.pi_pos.le
  dsimp [envelopeExponent]
  nlinarith [sq_nonneg (t - 9 / 4), sq_nonneg (t ^ 2 - (A + 1) / 2)]

private theorem theta_summand_supergaussian (A : ℝ) (n : ℕ) (x : ℝ) :
    thetaSummand n x ≤ thetaMajorant n *
      Real.exp (envelopeExponent A - A * x ^ 2) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let t : ℝ := |x|
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  change (4 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * t / 2) -
    6 * Real.pi * m ^ 2 * Real.exp (5 * t / 2)) *
    Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t)) ≤ _
  calc
    _ ≤ (4 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * t / 2)) *
        Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact sub_le_self _ (by positivity)
    _ = 4 * Real.pi ^ 2 * m ^ 4 *
        Real.exp (9 * t / 2 - Real.pi * m ^ 2 * Real.exp (2 * t)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 4 * Real.pi ^ 2 * m ^ 4 *
        Real.exp (-Real.pi * m ^ 2 / 2 + envelopeExponent A - A * t ^ 2) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (theta_exponent_bound A m t hm (abs_nonneg x))) (by positivity)
    _ = _ := by
      rw [show -Real.pi * m ^ 2 / 2 + envelopeExponent A - A * t ^ 2 =
        -Real.pi * m ^ 2 / 2 + (envelopeExponent A - A * x ^ 2) by
          dsimp [t]; rw [sq_abs]; ring, Real.exp_add]
      dsimp [thetaMajorant, m]
      ring

private theorem source_theta_supergaussian_bound (A x : ℝ) :
    sourceThetaKernel x ≤ (∑' n, thetaMajorant n) *
      Real.exp (envelopeExponent A - A * x ^ 2) := by
  change (∑' n, thetaSummand n x) ≤ _
  simpa only [tsum_mul_right] using
    (source_theta_summable x).tsum_le_tsum (theta_summand_supergaussian A · x)
      (source_theta_majorant_summable.mul_right
        (Real.exp (envelopeExponent A - A * x ^ 2)))

private def weightedMoment (k : ℕ) (A B x : ℝ) : ℝ :=
  |x| ^ k * Real.exp (A * x ^ 2 + B * |x|) * sourceThetaKernel x

private theorem weighted_moment_integrable (k : ℕ) (A B : ℝ) :
    Integrable (weightedMoment k A B) := by
  let S : ℝ := ∑' n, thetaMajorant n
  let C : ℝ := S * Real.exp (envelopeExponent (A + 2) + B ^ 2 / 4)
  have hS : 0 ≤ S := tsum_nonneg (fun n => by dsimp [thetaMajorant]; positivity)
  have hg : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-x ^ 2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num)
      (s := (k : ℝ)) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))).norm
    simpa only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), neg_one_mul] using h
  apply (hg.const_mul C).mono'
    (show Continuous (weightedMoment k A B) by
      unfold weightedMoment
      exact ((continuous_abs.pow k).mul (by fun_prop)).mul source_theta_continuous
    ).aestronglyMeasurable
  filter_upwards [] with x
  have hK := (source_theta_gaussian_bound x).1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weightedMoment k A B x by
    unfold weightedMoment; positivity)]
  have hlin : B * |x| ≤ x ^ 2 + B ^ 2 / 4 := by
    nlinarith [sq_nonneg (|x| - B / 2), sq_abs x]
  have he : Real.exp (A * x ^ 2 + B * |x|) * sourceThetaKernel x ≤
      C * Real.exp (-x ^ 2) := by
    calc
      _ ≤ Real.exp (A * x ^ 2 + B * |x|) *
          (S * Real.exp (envelopeExponent (A + 2) - (A + 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (source_theta_supergaussian_bound (A + 2) x)
          (Real.exp_pos _).le
      _ = S * Real.exp (envelopeExponent (A + 2) - 2 * x ^ 2 + B * |x|) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ S * Real.exp (envelopeExponent (A + 2) + B ^ 2 / 4 - x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hS
      _ = C * Real.exp (-x ^ 2) := by
        dsimp [C]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  calc
    weightedMoment k A B x ≤ |x| ^ k * (C * Real.exp (-x ^ 2)) := by
      dsimp [weightedMoment]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) k)
    _ = C * (|x| ^ k * Real.exp (-x ^ 2)) := by ring

private def heatIntegrand (k : ℕ) (τ z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ k * (sourceThetaKernel x : ℂ) *
    Complex.exp (τ * (x : ℂ) ^ 2 + Complex.I * z * (x : ℂ))

/-- Raw Fourier moments of the same heated theta source, with complex heat time. -/
def thetaHeatMoment (k : ℕ) (τ z : ℂ) : ℂ := ∫ x : ℝ, heatIntegrand k τ z x

private theorem heat_integrand_continuous (k : ℕ) (τ z : ℂ) :
    Continuous (heatIntegrand k τ z) := by
  unfold heatIntegrand
  exact ((Complex.continuous_ofReal.pow k).mul
    (Complex.continuous_ofReal.comp source_theta_continuous)).mul (by fun_prop)

private theorem heat_integrand_bound (k : ℕ) (τ z : ℂ) (A B x : ℝ)
    (hτ : ‖τ‖ ≤ A) (hz : ‖z‖ ≤ B) :
    ‖heatIntegrand k τ z x‖ ≤ weightedMoment k A B x := by
  have hre : (τ * (x : ℂ) ^ 2 + Complex.I * z * (x : ℂ)).re =
      τ.re * x ^ 2 - z.im * x := by
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  have ht := mul_le_mul_of_nonneg_right ((Complex.re_le_norm τ).trans hτ) (sq_nonneg x)
  have hi : -z.im * x ≤ B * |x| := by
    calc
      _ ≤ |-z.im * x| := le_abs_self _
      _ = |z.im| * |x| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg x)
  simp only [heatIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (source_theta_gaussian_bound x).1, Complex.norm_exp, hre]
  calc
    _ ≤ |x| ^ k * sourceThetaKernel x * Real.exp (A * x ^ 2 + B * |x|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg (pow_nonneg (abs_nonneg x) k) (source_theta_gaussian_bound x).1.le)
    _ = _ := by unfold weightedMoment; ring

private theorem heat_integrand_integrable (k : ℕ) (τ z : ℂ) :
    Integrable (heatIntegrand k τ z) :=
  (weighted_moment_integrable k ‖τ‖ ‖z‖).mono'
    (heat_integrand_continuous k τ z).aestronglyMeasurable
    (Eventually.of_forall (fun x => heat_integrand_bound k τ z ‖τ‖ ‖z‖ x le_rfl le_rfl))

private theorem heat_time_derivative (k : ℕ) (τ z : ℂ) (x : ℝ) :
    HasDerivAt (fun w : ℂ => heatIntegrand k w z x)
      (heatIntegrand (k + 2) τ z x) τ := by
  convert! ((((hasDerivAt_id τ).mul_const ((x : ℂ) ^ 2)).add_const
    (Complex.I * z * (x : ℂ))).cexp.const_mul
      ((x : ℂ) ^ k * (sourceThetaKernel x : ℂ))) using 1 <;>
    simp only [heatIntegrand, pow_add] <;> ring

private theorem heat_space_derivative (k : ℕ) (τ z : ℂ) (x : ℝ) :
    HasDerivAt (fun w : ℂ => heatIntegrand k τ w x)
      (Complex.I * heatIntegrand (k + 1) τ z x) z := by
  convert! (((((hasDerivAt_id z).const_mul Complex.I).mul_const (x : ℂ)).const_add
    (τ * (x : ℂ) ^ 2)).cexp.const_mul
      ((x : ℂ) ^ k * (sourceThetaKernel x : ℂ))) using 1 <;>
    simp only [heatIntegrand, pow_succ] <;> ring

private theorem norm_le_near {z w : ℂ} (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ ‖z‖ + 1 := by
  have h : ‖w - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  calc
    ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (w - z) z
    _ ≤ _ := by linarith

private theorem moment_transport (k : ℕ) (τ z : ℂ) :
    HasDerivAt (fun w => thetaHeatMoment k w z) (thetaHeatMoment (k + 2) τ z) τ ∧
    HasDerivAt (thetaHeatMoment k τ) (Complex.I * thetaHeatMoment (k + 1) τ z) z := by
  constructor
  · have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x => heatIntegrand k w z x)
      (F' := fun w x => heatIntegrand (k + 2) w z x)
      (bound := weightedMoment (k + 2) (‖τ‖ + 1) ‖z‖)
      (Metric.ball_mem_nhds τ (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall (fun w => (heat_integrand_continuous k w z).aestronglyMeasurable))
      (heat_integrand_integrable k τ z)
      (heat_integrand_continuous (k + 2) τ z).aestronglyMeasurable
      (Eventually.of_forall (fun x w hw =>
        heat_integrand_bound (k + 2) w z (‖τ‖ + 1) ‖z‖ x (norm_le_near hw) le_rfl))
      (weighted_moment_integrable (k + 2) (‖τ‖ + 1) ‖z‖)
      (Eventually.of_forall (fun x w _ => heat_time_derivative k w z x))
    exact h.2
  · have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x => heatIntegrand k τ w x)
      (F' := fun w x => Complex.I * heatIntegrand (k + 1) τ w x)
      (bound := weightedMoment (k + 1) ‖τ‖ (‖z‖ + 1))
      (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall (fun w => (heat_integrand_continuous k τ w).aestronglyMeasurable))
      (heat_integrand_integrable k τ z)
      ((heat_integrand_continuous (k + 1) τ z).const_mul Complex.I).aestronglyMeasurable
      (Eventually.of_forall (fun x w hw => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact heat_integrand_bound (k + 1) τ w ‖τ‖ (‖z‖ + 1) x le_rfl (norm_le_near hw)))
      (weighted_moment_integrable (k + 1) ‖τ‖ (‖z‖ + 1))
      (Eventually.of_forall (fun x w _ => heat_space_derivative k τ w x))
    simpa only [thetaHeatMoment, integral_const_mul] using h.2

/-- Every complex heat time and every raw Fourier moment belong to one common
theta family. Its two derivative recursions give the backward heat equation,
and its time-zero slice is the actual pole-free completed zeta function. -/
theorem actual_theta_heat_jet_transport :
    (∀ (k : ℕ) (τ z : ℂ), Integrable (heatIntegrand k τ z) ∧
      HasDerivAt (fun w => thetaHeatMoment k w z) (thetaHeatMoment (k + 2) τ z) τ ∧
      HasDerivAt (thetaHeatMoment k τ) (Complex.I * thetaHeatMoment (k + 1) τ z) z) ∧
    (∀ z : ℂ, thetaHeatMoment 0 0 z = xiReading ((1 / 2 : ℂ) + Complex.I * z)) ∧
    (∀ τ z : ℂ, deriv (fun w => thetaHeatMoment 0 w z) τ =
      -deriv (deriv (thetaHeatMoment 0 τ)) z) := by
  refine ⟨fun k τ z => ⟨heat_integrand_integrable k τ z, moment_transport k τ z⟩, ?_, ?_⟩
  · intro z
    simpa only [thetaHeatMoment, heatIntegrand, pow_zero, one_mul, zero_mul, zero_add]
      using source_theta_fourier_eq_xi z
  · intro τ z
    have hfun : deriv (thetaHeatMoment 0 τ) = fun w => Complex.I * thetaHeatMoment 1 τ w :=
      funext (fun w => (moment_transport 0 τ w).2.deriv)
    rw [(moment_transport 0 τ z).1.deriv, hfun,
      ((moment_transport 1 τ z).2.const_mul Complex.I).deriv]
    simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

#print axioms actual_theta_heat_jet_transport

end D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport
