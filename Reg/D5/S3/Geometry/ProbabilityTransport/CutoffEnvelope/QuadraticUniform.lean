import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate

/-! Source-bound audit of the absolute-slope readout in the two-tail branch. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

open private uniformCap from D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform

set_option autoImplicit false

noncomputable section

private abbrev slopeSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization slopeSignature :=
  realize slopeSignature (fun _ _ b => |b|) (fun e => nomatch e)

private def rejected : Realization slopeSignature :=
  realize slopeSignature (fun _ _ b => |b| + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := slopeSignature
  Law O := ∀ {κ : ℝ≥0} (_ : 0 < (κ : ℝ)) {B b : ℝ} (_ : 0 ≤ B),
    let m := min B (2 * (κ : ℝ))
    let q := m / (κ : ℝ)
    let r := 1 - q/2
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (uniformCap κ) B b
    (|b| ≤ q → H = (κ : ℝ)*(O.readout () () b)^2/2 + 2*(κ : ℝ)*(1-r^3)/3) ∧
    (q ≤ |b| → |b| ≤ 2 →
      H = m*|b|^2/4 + (κ : ℝ)*(q-q^2/2)*|b| + (κ : ℝ)*(q-q^2+q^3/3)) ∧
    (2 ≤ |b| → H = m*(|b|-1) + (κ : ℝ)*(q-q^2/2)*|b| + (κ : ℝ)*(q-q^2+q^3/3))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (κ := 1) (by norm_num) (B := 1) (b := 0) (by norm_num)
  have horig := quadratic_uniform_envelope (κ := 1) (by norm_num)
    (B := 1) (b := 0) (by norm_num)
  norm_num [rejected, realize] at h horig
  linarith only [h, horig]

private theorem dependence : ObservationalDependence slopeSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change |(0 : ℝ)| ≠ |(1 : ℝ)|
  norm_num

def family : Registration arena (type_of% @quadratic_uniform_envelope) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_uniform_envelope, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_uniform_envelope) (Realization slopeSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_uniform_envelope.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopeSignature (fun _ _ b => |b|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "fn", "arg", "fn", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform
