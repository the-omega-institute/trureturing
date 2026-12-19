import D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the lower density bound in the target profile's positive-mass budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer

open _root_.CostTransport.CompactSignedProfileTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization signature :=
  realize signature (fun _ _ lo => lo) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law O := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {A ε : ℝ}
    (_hA : 0 < A) (_hε : 0 ≤ ε) (_hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) A)
    (_hCDF : ∀ x ∈ Icc (0 : ℝ) A, |μ.real (Iic x) - x / A| ≤ ε)
    (P Q : Measure ℝ)
    (_hPQ : (P = μ ∧ Q = ENNReal.ofReal (A⁻¹) • volume.restrict (Icc 0 A)) ∨
      (P = ENNReal.ofReal (A⁻¹) • volume.restrict (Icc 0 A) ∧ Q = μ))
    (h : ℝ → ℝ) (_hm : Measurable h) (lo hi : ℝ≥0)
    (_h0 : ∫ x, h x ∂P = 0) (_hcap : ∀ᵐ x ∂P, |h x| ≤ (hi : ℝ) - (lo : ℝ))
    (_hpos : (∫ x, max (h x) 0 ∂P) ≤ min (1 - (lo : ℝ)) ((hi : ℝ) - 1)),
    ∃ k : ℝ → ℝ, Measurable k ∧ (∫ x, k x ∂Q) = 0 ∧
      (∀ᵐ x ∂Q, |k x| ≤ (hi : ℝ) - (lo : ℝ)) ∧
      (∫ x, max (k x) 0 ∂Q) ≤ min (1 - (O.readout () () lo : ℝ)) ((hi : ℝ) - 1) ∧
      ∀ (f : ℝ → ℝ), ∀ L ≥ 0,
        (∀ x ∈ Icc (0 : ℝ) A, ∀ y ∈ Icc (0 : ℝ) A, |f x - f y| ≤ L * |x - y|) →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * f y ∂Q| ≤
          2 * min (1 - (lo : ℝ)) ((hi : ℝ) - 1) * L * A * ε

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let h : ℝ → ℝ := fun _ => 0
  have supp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Icc 0 1
    exact (mem_ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  have cdfBound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |μ.real (Iic x) - x / 1| ≤ 1 := by
    change |(Measure.dirac (0 : ℝ)).real (Iic x) - x / 1| ≤ 1
    have hmem : (0 : ℝ) ∈ Iic x := hx.1
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem hmem]
    change |(1 : ℝ≥0∞).toReal - x / 1| ≤ 1
    simp only [ENNReal.toReal_one, div_one]
    exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have carrier :
      μ = μ ∧ ν = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume.restrict (Icc 0 1) := by
    simp [ν]
  obtain ⟨k, _, _, _, hpos, _⟩ := law μ (A := 1) (ε := 1) zero_lt_one zero_le_one supp cdfBound
    μ ν (Or.inl carrier) h measurable_const 0 2 (by simp [h])
    (Filter.Eventually.of_forall fun _ => by norm_num [h]) (by norm_num [h])
  change (∫ x, max (k x) 0 ∂ν) ≤ min (1 - (2 : ℝ)) (2 - 1) at hpos
  have hnonneg : 0 ≤ ∫ x, max (k x) 0 ∂ν := integral_nonneg (fun _ => le_max_right _ _)
  norm_num at hpos
  linarith

def sourceRegistration : Registration arena
    (type_of% (@exists_feasible_transfer_of_uniform_cdf_error)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_feasible_transfer_of_uniform_cdf_error, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩


def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_feasible_transfer_of_uniform_cdf_error) (Realization signature) Unit Unit where
  unitName :=
    `CostTransport.CompactSignedProfileTransfer.exists_feasible_transfer_of_uniform_cdf_error.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ lo => lo) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CompactSignedProfileTransfer
