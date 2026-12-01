import D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The mass of the unweighted single-zero profile reads the normalized central coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit

open _root_.D5.S3.Analytic.OriginalHalfBinomialIntegral (b)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal Topology

private abbrev endpointSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ m => b m) (fun e => nomatch e)

private def endpointRejected : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def endpointArena : Arena where
  signature := endpointSignature
  Law R := ∀ m : ℕ,
    (∫ u : ℝ, deficit m 1 u) = 2 * Real.pi * m * R.readout () () m

private theorem endpoint_rejected_law : ¬ endpointArena.Law endpointRejected := by
  intro h
  have h0 := h 1
  have h1 := endpoint_deficit_mass 1
  rw [h1] at h0
  norm_num [endpointRejected, realize, b, Nat.centralBinom] at h0

private theorem endpoint_dependence : ObservationalDependence endpointSignature endpointActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  norm_num [endpointActual, realize, b, Nat.centralBinom]

def endpointFamily : Registration endpointArena (type_of% @endpoint_deficit_mass) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨@endpoint_deficit_mass, endpointRejected, endpoint_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    endpointArena.Law endpointActual endpointRejected endpoint_rejected_law
  dependence := endpoint_dependence

def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_deficit_mass) (Realization endpointSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit.endpoint_deficit_mass.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ _ m => b m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev localizationSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature NNReal (fun _ => ℝ) (fun _ => ℝ)

private def localizationActual : Realization localizationSignature :=
  realize localizationSignature (fun _ a γ => cauchyPDFReal 0 a γ) (fun e => nomatch e)

private def localizationRejected : Realization localizationSignature :=
  realize localizationSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def localizationArena : Arena where
  signature := localizationSignature
  Law R := ∀ (a : ℝ≥0), 0 < a → ∀ (γ : ℝ) (m : ℕ),
    (∀ r ∈ Icc (0 : ℝ) 1, Integrable (deficit m r) ∧
      ∀ h : ℝ, 0 < h → Integrable
        (fun t : ℝ => deficit m r ((t - γ) / h) * cauchyPDFReal 0 a t)) ∧
    TendstoUniformlyOn
      (fun h r : ℝ => h⁻¹ *
        ∫ t : ℝ, deficit m r ((t - γ) / h) * cauchyPDFReal 0 a t)
      (fun r : ℝ => R.readout () a γ * ∫ u : ℝ, deficit m r u)
      (𝓝[>] (0 : ℝ)) (Icc (0 : ℝ) 1)

private theorem localization_rejected_law : ¬ localizationArena.Law localizationRejected := by
  intro h
  have hdepth : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hpos : 0 < (1 : ℝ≥0) := zero_lt_one
  have hactual := (poisson_deficit_localization 1 hpos 0 1).2.tendsto_at hdepth
  have hbad := (h 1 hpos 0 1).2.tendsto_at hdepth
  have heq := tendsto_nhds_unique hactual hbad
  change cauchyPDFReal 0 1 0 * (∫ u : ℝ, deficit 1 1 u) = 0 * (∫ u : ℝ, deficit 1 1 u)
    at heq
  have hmass : 0 < ∫ u : ℝ, deficit 1 1 u := by
    rw [endpoint_deficit_mass]
    norm_num [b, Nat.centralBinom]
    exact Real.pi_pos
  exact (mul_pos (cauchyPDF_pos 0 hpos.ne' 0) hmass).ne' (heq.trans (zero_mul _))

private theorem localization_dependence :
    ObservationalDependence localizationSignature localizationActual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change cauchyPDFReal 0 1 0 ≠ cauchyPDFReal 0 1 1
  norm_num [cauchyPDFReal_def, Real.pi_ne_zero]

def localizationFamily : Registration localizationArena (type_of% @poisson_deficit_localization)
    where
  actual := localizationActual
  bridge := Iff.rfl
  variation := ⟨@poisson_deficit_localization, localizationRejected, localization_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    localizationArena.Law localizationActual localizationRejected localization_rejected_law
  dependence := localization_dependence

def localizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@poisson_deficit_localization) (Realization localizationSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit.poisson_deficit_localization.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit.localizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨localizationArena⟩
  objectArena := .source ⟨localizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localizationArena ⟨localizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize localizationSignature (fun _ a γ => cauchyPDFReal 0 a γ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit
