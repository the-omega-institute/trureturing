import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
import Reg.Support.DependentFamily

/-! Source-bound audit of unital qubit weighted ellipsoid optimality. -/

namespace Reg.D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality

open _root_.D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped CStarAlgebra ComplexOrder MatrixOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- Observe extended-real equality in the joint-to-mixed infimum identity. -/
abbrev signature : Signature where
  Params := Unit
  State _ := EReal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := EReal → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

/-- Retain every unital qubit channel and all three extended-real infimum equalities. -/
abbrev arena : Arena where
  signature := signature
  Law r := ∀ N : Channel, IsUnital N →
    r.readout () () (jointInf N) (stateInf N mixed) ∧
    stateInf N mixed = scaledInf N ∧
    scaledInf N = shiftedInf N

private def idChannel : Channel where
  toCompletelyPositiveMap :=
    { toLinearMap := LinearMap.id
      map_cstarMatrix_nonneg' := fun _ _ h => by simpa using h }
  trace_preserving := fun _ => rfl

private theorem idChannel_unital :
    D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality.IsUnital idChannel := by
  change CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (1 : QubitMatrix)) = 1
  simp

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h idChannel idChannel_unital).1 (result idChannel idChannel_unital).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : EReal), (1 : EReal), ?_⟩
  intro h
  have hbad : (1 : EReal) = (0 : EReal) := Eq.mp (congrFun h (0 : EReal)) rfl
  exact one_ne_zero hbad

def source_registration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit := {
  unitName := `D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality.result.__information_unit
  realizationName :=
    `Reg.D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
    definition := some {
      owner := `D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
      name := `D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms source_registration

end
end Reg.D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
