/- GID: D5/S3/Quantum/Analysis/Wigner/ThermalState
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/ThermalState
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive trace-one realization of the centered thermal Wigner kernel. -/

import D5.S3.Quantum.Analysis.IntegralKernelGram
import D5.S3.Quantum.Analysis.Wigner.ThermalGaussian
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import OmegaBuild.Commands

/-! # Positive trace-one realization of the centered thermal Gaussian -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace NullConeGravity HilbertSchmidt
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace

namespace D5.S3.Quantum.Analysis.Wigner

local notation "Position" => Lp ℂ 2 (volume : Measure ℝ)

private def envelope (s x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (Real.pi * s)))⁻¹ * Real.exp (-x ^ 2 / (2 * s))

/-- The feature kernel whose column Gram product is the exact centered thermal kernel. -/
def thermalFeature (s : ℝ) (ax : ℝ × ℝ) : ℂ :=
  (envelope s ax.2 * packet (Real.sqrt (s - 1 / s) * ax.2) ax.1 : ℝ)

private theorem envelope_sq (s x : ℝ) :
    envelope s x ^ 2 = (Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-(1 / s) * x ^ 2) := by
  unfold envelope
  rw [mul_pow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 2
  ring

private theorem envelope_sq_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => envelope s x ^ 2) := by
  simp_rw [envelope_sq]
  exact (integrable_exp_neg_mul_sq (one_div_pos.mpr hs)).const_mul _

private theorem integral_envelope_sq {s : ℝ} (hs : 0 < s) :
    (∫ x, envelope s x ^ 2) = 1 := by
  simp_rw [envelope_sq]
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div, div_one]
  exact inv_mul_cancel₀ (by positivity)

private theorem thermalFeature_sq_section (s x : ℝ) :
    (∫ a : ℝ, ‖thermalFeature s (a, x)‖ ^ 2) = envelope s x ^ 2 := by
  simp only [thermalFeature, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul]
  simp only [sq, packet_overlap, sub_self, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]

private theorem thermalFeature_sq_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun ax => ‖thermalFeature s ax‖ ^ 2)
      ((volume : Measure ℝ).prod volume) := by
  apply (integrable_prod_iff' (by unfold thermalFeature envelope packet; fun_prop)).2
  refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
  · simp only [thermalFeature, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have hp := (memLp_two_iff_integrable_sq_norm
      (memLp_packet (Real.sqrt (s - 1 / s) * x)).aestronglyMeasurable).1
        (memLp_packet (Real.sqrt (s - 1 / s) * x))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    exact hp.const_mul _
  · simp only [Real.norm_of_nonneg (sq_nonneg _), thermalFeature_sq_section]
    exact envelope_sq_integrable hs

/-- The Gaussian feature is square integrable on the actual Lebesgue product space. -/
theorem memLp_thermalFeature {s : ℝ} (hs : 0 < s) :
    MemLp (thermalFeature s) 2 ((volume : Measure ℝ).prod volume) :=
  (memLp_two_iff_integrable_sq_norm (by unfold thermalFeature envelope packet; fun_prop)).2
    (thermalFeature_sq_integrable hs)

private theorem thermalFeature_sq_integral {s : ℝ} (hs : 0 < s) :
    (∫ ax, ‖thermalFeature s ax‖ ^ 2 ∂((volume : Measure ℝ).prod volume)) = 1 := by
  rw [integral_prod_symm _ (thermalFeature_sq_integrable hs)]
  simp only [thermalFeature_sq_section, integral_envelope_sq hs]

/-- The column overlap recovers the very kernel used in the Wigner transform. -/
theorem thermalFeature_gram {s : ℝ} (hs : 1 ≤ s) (xy : ℝ × ℝ) :
    (∫ a : ℝ, conj (thermalFeature s (a, xy.1)) * thermalFeature s (a, xy.2)) =
      thermalKernel s xy := by
  rcases xy with ⟨x, y⟩
  let c := Real.sqrt (s - 1 / s)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hc : c ^ 2 = s - 1 / s := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hs₀).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s by positivity)]
  calc
    _ = ((envelope s x * envelope s y *
        ∫ a : ℝ, packet (c * x) a * packet (c * y) a : ℝ) : ℂ) := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        simp only [thermalFeature, Complex.conj_ofReal]
        simp only [Complex.ofReal_mul, c]
        ring
    _ = _ := by
      rw [packet_overlap]
      unfold envelope thermalKernel
      rw [Complex.ofReal_inj]
      have hp : (Real.sqrt (Real.sqrt (Real.pi * s)))⁻¹ ^ 2 =
          (Real.sqrt (Real.pi * s))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have he : -x ^ 2 / (2 * s) + -y ^ 2 / (2 * s) + -(c * x - c * y) ^ 2 / 4 =
          -((x + y) / 2) ^ 2 / s - s * (x - y) ^ 2 / 4 := by
        rw [← mul_sub, mul_pow, hc]
        ring
      change (_ * _ * Real.exp _) = _
      rw [← he, Real.exp_add, Real.exp_add, ← hp]
      ring

/-- The exact thermal position kernel is in L² throughout the positive-state range. -/
theorem memLp_thermalKernel {s : ℝ} (hs : 1 ≤ s) :
    MemLp (thermalKernel s) 2 ((volume : Measure ℝ).prod volume) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hprod : Integrable (fun xy : ℝ × ℝ => envelope s xy.1 ^ 2 * envelope s xy.2 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (envelope_sq_integrable hs₀).mul_prod (envelope_sq_integrable hs₀)
  have hpositive := mul_nonneg (sub_nonneg.mpr hs) hs₀.le
  have hdelta : 0 ≤ s - 1 / s :=
    sub_nonneg.mpr ((div_le_iff₀ hs₀).2 (by linarith))
  apply (memLp_two_iff_integrable_sq_norm (by unfold thermalKernel; fun_prop)).2
  apply hprod.mono' (by unfold thermalKernel; fun_prop)
  exact Filter.Eventually.of_forall fun ⟨x, y⟩ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [thermalKernel, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, envelope_sq, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    have he : (2 : ℝ) * (-((x + y) / 2) ^ 2 / s - s * (x - y) ^ 2 / 4) =
        (-(1 / s) * x ^ 2 + -(1 / s) * y ^ 2) - (s - 1 / s) * (x - y) ^ 2 / 2 := by ring
    rw [he, show ∀ (u v a b : ℝ), (u * a) * (v * b) = (u * v) * (a * b) by
      intros; ring, ← Real.exp_add, ← sq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_self _ (by positivity))) (sq_nonneg _)

/-- One-mode position L² admits a countable complex Hilbert basis. -/
theorem position_basis :
    ∃ (w : Set Position) (b : HilbertBasis w ℂ Position), Countable w := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ Position
  have : IsSeparable (volume : Measure ℝ) := isSeparable_of_sigmaFinite volume
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let u : w → Set Position := fun i => Metric.ball (b i) (1 / 2)
  have hd : Pairwise (fun i j => Disjoint (u i) (u j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hd₁ := Metric.mem_ball.mp hz
    have hd₂ := Metric.mem_ball.mp hz'
    rw [dist_comm] at hd₁
    have hd₃ := dist_triangle (b i) z (b j)
    have hs : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, b.orthonormal.2 hij, b.orthonormal.1 i, b.orthonormal.1 j]
      norm_num
    rw [dist_eq_norm] at hd₃
    nlinarith [norm_nonneg (b i - b j)]
  exact ⟨w, b, hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)⟩

/-- The normalized thermal kernel defines a positive trace-one operator on position L². -/
theorem thermal_state {s : ℝ} (hs : 1 ≤ s) :
    let ρ := integralKernelOp volume (thermalKernel s) (memLp_thermalKernel hs)
    0 ≤ ρ ∧ ∃ hρ : IsTraceClass ρ, trace ρ hρ = 1 := by
  let hF := memLp_thermalFeature (zero_lt_one.trans_le hs)
  let A := integralKernelOp volume (thermalFeature s) hF
  have hEq : integralKernelOp volume (thermalKernel s) (memLp_thermalKernel hs) =
      star A * A := by
    have hG := thermalFeature_gram hs
    have hmem : MemLp (fun xy => ∫ a : ℝ,
        conj (thermalFeature s (a, xy.1)) * thermalFeature s (a, xy.2)) 2
        ((volume : Measure ℝ).prod volume) :=
      (memLp_thermalKernel hs).ae_eq (.of_forall fun xy => (hG xy).symm)
    exact (integralKernelOp_congr_ae volume _ hmem (.of_forall fun xy => (hG xy).symm)).trans
      (integralKernelOp_gram volume _ hF hmem)
  dsimp only
  rw [hEq]
  refine ⟨star_mul_self_nonneg A,
    isTraceClass_star_mul_self_of_isHilbertSchmidt (integralKernelOp_hilbertSchmidt volume _ hF),
    ?_⟩
  obtain ⟨w, b, hw⟩ := position_basis
  have : Countable w := hw
  simpa only [thermalFeature_sq_integral (zero_lt_one.trans_le hs), Complex.ofReal_one] using
    integralKernelOp_trace_star_mul volume b (thermalFeature s) hF

end D5.S3.Quantum.Analysis.Wigner
