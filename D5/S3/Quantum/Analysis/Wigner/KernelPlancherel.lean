/- GID: D5/S3/Quantum/Analysis/Wigner/KernelPlancherel
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/KernelPlancherel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partial Plancherel for Wigner transforms in the mass-one quadratures. -/

import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram
import D5.S3.Quantum.Analysis.Wigner.PacketMass
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Prod
import OmegaBuild.Commands

/-! # Partial Plancherel in the real Wigner quadratures -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt
open scoped FourierTransform SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)

private def kernelCoordinates : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 - z.2 / 2, z.1 + z.2 / 2)
  invFun z := ((z.1 + z.2) / 2, z.2 - z.1)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  measurable_toFun := by
    change Measurable (fun z : ℝ × ℝ => (z.1 - z.2 / 2, z.1 + z.2 / 2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × ℝ => ((z.1 + z.2) / 2, z.2 - z.1))
    fun_prop

private theorem kernelCoordinates_preserves : MeasurePreserving kernelCoordinates μ₂ μ₂ := by
  let A : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 - z.1 / 2)
  have hA : MeasurePreserving A μ₂ μ₂ :=
    (MeasurePreserving.id μ).skew_product (g := fun u x : ℝ => x - u / 2)
      (by fun_prop) (.of_forall fun u => (measurePreserving_sub_right μ (u / 2)).map_eq)
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) μ₂ μ₂ := measurePreserving_swap
  convert (measurePreserving_prod_add μ μ).comp (hs.comp (hA.comp hs)) using 1
  funext z
  change (z.1 - z.2 / 2, z.1 + z.2 / 2) = (z.1 - z.2 / 2, z.1 - z.2 / 2 + z.2)
  congr 1
  ring

/-- The canonical inverse Fourier transform of a relative-coordinate kernel section. -/
theorem wigner_section_transform (K : ℝ × ℝ → ℂ) (q p : ℝ) (S : 𝓢(ℝ, ℂ))
    (hS : ∀ u, S u = K (q - u / 2, q + u / 2)) :
    wigner K (q, p) = (2 * (Real.pi : ℂ))⁻¹ * (𝓕⁻ S) (p / (2 * Real.pi)) := by
  rw [wigner, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [hS]
    simp only [RCLike.inner_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem wigner_section_plancherel (K : ℝ × ℝ → ℂ) (q : ℝ) (S : 𝓢(ℝ, ℂ))
    (hS : ∀ u, S u = K (q - u / 2, q + u / 2)) :
    (∫ p : ℝ, ‖wigner K (q, p)‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖K (q - u / 2, q + u / 2)‖ ^ 2 := by
  have hP := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ S)
  rw [FourierTransform.fourier_fourierInv_eq] at hP
  have hpos : 0 < 2 * Real.pi := by positivity
  simp_rw [wigner_section_transform K q _ S hS, norm_mul, mul_pow, norm_inv, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [integral_const_mul]
  calc
    _ = (2 * Real.pi)⁻¹ ^ 2 * (|2 * Real.pi| • ∫ x : ℝ, ‖(𝓕⁻ S) x‖ ^ 2) :=
      congrArg ((2 * Real.pi)⁻¹ ^ 2 * ·)
        (Measure.integral_comp_div (fun x : ℝ => ‖(𝓕⁻ S) x‖ ^ 2) (2 * Real.pi))
    _ = _ := by
      rw [abs_of_pos hpos, smul_eq_mul, ← mul_assoc, ← hP]
      simp_rw [hS]
      field_simp

/-- Partial Plancherel in the (dq,dp) convention. Its constant follows from
the inverse Fourier argument (p/(2pi)) and the unit-Jacobian kernel coordinates. -/
theorem wigner_norm_sq {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 μ₂)
    (hsec : ∀ q : ℝ, ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = K (q - u / 2, q + u / 2))
    (hW : Integrable (fun z => ‖wigner K z‖ ^ 2) μ₂) :
    (∫ xy, ‖K xy‖ ^ 2 ∂μ₂) = 2 * Real.pi * ∫ z, ‖wigner K z‖ ^ 2 ∂μ₂ := by
  have hKsq : Integrable (fun xy => ‖K xy‖ ^ 2) μ₂ :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  have hC := kernelCoordinates_preserves
  have hp (q : ℝ) : (∫ p : ℝ, ‖wigner K (q, p)‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖K (q - u / 2, q + u / 2)‖ ^ 2 := by
    obtain ⟨S, hS⟩ := hsec q
    exact wigner_section_plancherel K q S hS
  have hF : (∫ z, ‖wigner K z‖ ^ 2 ∂μ₂) =
      (2 * Real.pi)⁻¹ * ∫ xy, ‖K xy‖ ^ 2 ∂μ₂ := by
    rw [integral_prod _ hW]
    simp_rw [hp]
    rw [integral_const_mul]
    change (2 * Real.pi)⁻¹ * (∫ q : ℝ, ∫ u : ℝ,
      ((fun xy => ‖K xy‖ ^ 2) ∘ kernelCoordinates) (q, u)) = _
    rw [← integral_prod _ (hC.integrable_comp_of_integrable hKsq)]
    exact congrArg ((2 * Real.pi)⁻¹ * ·) (hC.integral_comp' (fun xy => ‖K xy‖ ^ 2))
  rw [hF, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]

/-- For kernels with Schwartz sections, the trace of the operator's positive square
is (2pi) times the squared Wigner norm. -/
theorem wigner_trace_star_mul {w : Set (Lp ℂ 2 μ)} [Countable w]
    (b : HilbertBasis w ℂ (Lp ℂ 2 μ)) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 μ₂)
    (hsec : ∀ q : ℝ, ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = K (q - u / 2, q + u / 2))
    (hW : Integrable (fun z => ‖wigner K z‖ ^ 2) μ₂) :
    let T := integralKernelOp μ K hK
    trace (star T * T)
        (isTraceClass_star_mul_self_of_isHilbertSchmidt (integralKernelOp_hilbertSchmidt μ K hK)) =
      ((2 * Real.pi * ∫ z, ‖wigner K z‖ ^ 2 ∂μ₂ : ℝ) : ℂ) := by
  dsimp only
  rw [integralKernelOp_trace_star_mul μ b, wigner_norm_sq hK hsec hW]

end D5.S3.Quantum.Analysis.Wigner
