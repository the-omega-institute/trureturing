import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Topology.QuantitativeFillings.ReverseLengthEvidence
import Reg.D5.S3.Topology.QuantitativeFillings.AppendRightEvidence

/-! Source selection binds the reverse-length readout to its complete telescope. -/
namespace Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.ReverseLength
open _root_.D5.S3.ConceptDynamics.InformationEscape
universe u
noncomputable section
def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.D5.S3.Topology.QuantitativeFillings.length_reverse.{u})
      (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.QuantitativeFillings.length_reverse.__information_unit
  realizationName :=
    `Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.ReverseLength.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ p => p.reverse.length) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuantitativeFillings.CountedDeformation
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration
end
end Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.ReverseLength

namespace Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.AppendRight
open _root_.D5.S3.ConceptDynamics.InformationEscape
universe u
noncomputable section

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.D5.S3.Topology.QuantitativeFillings.Deformation.append_right.{u})
      (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.QuantitativeFillings.Deformation.append_right.__information_unit
  realizationName :=
    `Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.AppendRight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ P n =>
      @decide (_root_.D5.S3.Topology.QuantitativeFillings.Deformation
        (P.p.comp P.r) (P.q.comp P.r) n) (Classical.propDecidable _))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuantitativeFillings.CountedDeformation
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration
end
end Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.AppendRight
