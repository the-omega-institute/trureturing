import Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment.Realization

/-! # Source binding for the complete attainment theorem -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
open Omega.Combinatorics.Graph.SeymourSharpness

noncomputable def registration :
    Contract.Registration (@exists_attainment) (DependentFamily.Realization signature)
      (type_of% (@Good.{0})) Unit where
  unitName := `D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment.exists_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ P x => goodReadout P x) (fun a => nomatch a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some (@Good.{0})
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.Attainment
