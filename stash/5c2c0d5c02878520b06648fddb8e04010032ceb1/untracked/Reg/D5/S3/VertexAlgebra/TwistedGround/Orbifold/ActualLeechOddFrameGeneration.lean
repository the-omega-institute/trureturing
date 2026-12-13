import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra
open ActualLeechIsingFrame (sign)
open _root_.D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration (sign_sq)

private abbrev signature : Signature where
  Params := Unit
  State _ := Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ b => sign b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law readout := ∀ b : Bool, readout.readout () () b ^ 2 = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h false
  change (0 : ℂ) ^ 2 = 1 at hz
  norm_num at hz

def signFamily : Registration arena (type_of% (@sign_sq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sign_sq, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), false, true, ?_⟩
    change sign false ≠ sign true
    norm_num [sign]

def signRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sign_sq) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration.sign_sq.__information_unit
  realizationName :=
    `Reg.D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration.signFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨signFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => sign b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration
