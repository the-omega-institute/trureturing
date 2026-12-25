import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
import Mathlib.Tactic.NormNum

/-! Actual squared null-axis coordinate; a row-constant intervention destroys the observed distinctness. -/
namespace Reg.D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
open _root_.D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Fin 3) (fun _ => Fin 4) (fun _ => ℚ)

private def actual : Realization sig :=
  realize sig (fun _ s j => (O s.castSucc j)^2) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ s _ => (O s.castSucc 0)^2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s : Fin 3) (i j : Fin 4) (_h : i≠j), (O s.castSucc i)^2 ≠ R.readout () s j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 0 1 (by decide)
  change (O (0:Fin 3).castSucc 0)^2 ≠ (O (0:Fin 3).castSucc 0)^2 at hz
  exact hz rfl

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(0:Fin 3), (0:Fin 4), (1:Fin 4), ?_⟩
  change (O (0:Fin 3).castSucc 0)^2 ≠ (O (0:Fin 3).castSucc 1)^2
  exact noMatchedCoordinates 0 0 1 (by decide)

def family : Registration arena (type_of% @noMatchedCoordinates) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@noMatchedCoordinates,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@noMatchedCoordinates) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.noMatchedCoordinates.__information_unit
  realizationName := `Reg.D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ s j => (O s.castSucc j)^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end
end Reg.D5.S3.Quantum.FourierCircuit.SignedHeronNoParityFixture
