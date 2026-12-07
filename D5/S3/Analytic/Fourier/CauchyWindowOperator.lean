/- GID: D5/S3/Analytic/Fourier/CauchyWindowOperator
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowOperator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict norm comparison for normalized Cauchy kernels on real windows. -/

import D5.S3.Analytic.Fourier.ExponentialWindowComparison

/-! Dilation transports the unit-coordinate Cauchy operator to its physical window. -/

noncomputable section

open MeasureTheory Set Filter

namespace D5.S3.Analytic.Fourier.CauchyWindowOperator

open ExponentialWindowComparison

/-- Lebesgue measure restricted to the window and normalized by its length. -/
def physicalMeasure (A : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * A)) • volume.restrict (Icc (-A) A)

private def dilation {A : ℝ} (hA : 0 < A) : ℝ ≃ᵐ ℝ :=
  (Homeomorph.mulLeft₀ A hA.ne').toMeasurableEquiv

private theorem dilation_apply {A : ℝ} (hA : 0 < A) (x : ℝ) : dilation hA x = A * x := rfl

private theorem dilation_preserving {A : ℝ} (hA : 0 < A) :
    MeasurePreserving (dilation hA) windowMeasure (physicalMeasure A) := by
  refine ⟨(dilation hA).measurable, ?_⟩
  have hs : (dilation hA) ⁻¹' Icc (-A) A = Icc (-1) 1 := by
    ext x
    change A * x ∈ Icc (-A) A ↔ x ∈ Icc (-1) 1
    simp only [mem_Icc]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(mul_le_mul_iff_right₀ hA).mp (by simpa [mul_comm x A] using h₁),
        (mul_le_mul_iff_right₀ hA).mp (by simpa [mul_comm x A] using h₂)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by simpa using mul_le_mul_of_nonneg_left h₁ hA.le,
        by simpa using mul_le_mul_of_nonneg_left h₂ hA.le⟩
  have hm : Measure.map (dilation hA) volume =
      ENNReal.ofReal A⁻¹ • (volume : Measure ℝ) := by
    change Measure.map (fun x => A * x) volume = _
    simpa only [abs_of_pos (inv_pos.mpr hA)] using Real.map_volume_mul_left hA.ne'
  rw [windowMeasure, Measure.map_smul, ← hs, ← (dilation hA).restrict_map,
    hm, Measure.restrict_smul, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · unfold physicalMeasure
    congr 2
    field_simp
  · exact (dilation hA).measurable.aemeasurable

/-- The complex Hilbert space of the physical window with normalized Lebesgue measure. -/
abbrev PhysicalL2 (A : ℝ) := Lp ℂ 2 (physicalMeasure A)

private def transport {A : ℝ} (hA : 0 < A) : PhysicalL2 A ≃ₗᵢ[ℂ] WindowL2 :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (dilation hA) (dilation_preserving hA)) (by
    intro f
    let h := dilation_preserving hA
    let h' := MeasurePreserving.symm (dilation hA) h
    let g : PhysicalL2 A := Lp.compMeasurePreserving (dilation hA).symm h' f
    use g
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g h,
      h.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f h')] with x hx hx'
    exact hx.trans (hx'.trans (by simp)))

private theorem transport_apply {A : ℝ} (hA : 0 < A) (f : PhysicalL2 A) :
    transport hA f =ᵐ[windowMeasure] (fun x => f (dilation hA x)) :=
  Lp.coeFn_compMeasurePreserving f (dilation_preserving hA)

/-- The operator on the physical window obtained by isometrically transporting the unit operator. -/
def physicalOperator {A : ℝ} (hA : 0 < A) : PhysicalL2 A →L[ℂ] PhysicalL2 A :=
  ((transport hA).symm : WindowL2 →L[ℂ] PhysicalL2 A) ∘L
    (windowOperator A ∘L (transport hA : PhysicalL2 A →L[ℂ] WindowL2))

/-- On the physical window the operator acts by the original Cauchy kernel. -/
theorem physicalOperator_apply {A : ℝ} (hA : 0 < A) (f : PhysicalL2 A) :
    physicalOperator hA f =ᵐ[physicalMeasure A]
      (fun x => ∫ y, (1 - Complex.I * (((x - y) / 2 : ℝ) : ℂ))⁻¹ * f y
        ∂physicalMeasure A) := by
  let d := dilation hA
  have heq : transport hA (physicalOperator hA f) = windowOperator A (transport hA f) := by
    change transport hA ((transport hA).symm (windowOperator A (transport hA f))) = _
    exact (transport hA).apply_symm_apply _
  let valid (z : ℝ) : Prop := physicalOperator hA f z =
    ∫ y, (1 - Complex.I * (((z - y) / 2 : ℝ) : ℂ))⁻¹ * f y ∂physicalMeasure A
  change ∀ᵐ z ∂physicalMeasure A, valid z
  rw [← (dilation_preserving hA).map_eq]
  rw [d.measurableEmbedding.ae_map_iff]
  filter_upwards [transport_apply hA (physicalOperator hA f),
    windowOperator_apply A (transport hA f)] with x hx hx'
  change _ = ∫ y, _ ∂physicalMeasure A
  rw [← hx, heq, hx']
  let k (y : ℝ) := (1 - Complex.I * (((d x - y) / 2 : ℝ) : ℂ))⁻¹ * f y
  change (∫ y, windowKernel A x y * transport hA f y ∂windowMeasure) = ∫ y, k y ∂physicalMeasure A
  rw [← (dilation_preserving hA).integral_comp d.measurableEmbedding k]
  apply integral_congr_ae
  filter_upwards [transport_apply hA f] with y hy
  rw [hy]
  simp only [k, windowKernel, d, dilation_apply]
  rw [show A * (x - y) = A * x - A * y by ring]

private theorem physicalOperator_norm {A : ℝ} (hA : 0 < A) :
    ‖physicalOperator hA‖ = ‖windowOperator A‖ := by
  simp only [physicalOperator, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- For every pair of positive half-widths, the normalized physical Cauchy operator has
strictly decreasing norm and strictly increasing half-width times norm. -/
theorem physical_window_operator_strict_comparison {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (A / B) * ‖physicalOperator hA‖ < ‖physicalOperator (hA.trans hAB)‖ ∧
      ‖physicalOperator (hA.trans hAB)‖ < ‖physicalOperator hA‖ := by
  rw [physicalOperator_norm hA, physicalOperator_norm (hA.trans hAB)]
  exact window_operator_strict_comparison hA hAB

end D5.S3.Analytic.Fourier.CauchyWindowOperator
