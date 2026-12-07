import Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity

namespace Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
open Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity.Audit_separable
  (arena signature registration)

noncomputable section

def separablePartialTransposeRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@separableCone_partialTranspose_posSemidef) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose.separableCone_partialTranspose_posSemidef.__information_unit,
  realizationName := `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.QuadbitMaximumPurity.Audit_separable.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ _ W => partialTranspose W) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose,
    definition := none,
    coordinates := #[0, 1],
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"],
      stateBinder := 2, functionOperand := false,
      stateOperand := none, booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end

end Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
