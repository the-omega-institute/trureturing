import D5.S0.Computability.ExactCheckCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the protocol on the given label type in the capacity equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.ExactCheckCapacity

open _root_.D5.S0.Computability.ExactCheckProtocol
open _root_.D5.S0.Computability.ExactCheckCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type
    (fun ι => Protocol ι 3) (fun ι => Protocol ι 3)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

/-- Both sides send the same bit in all rounds, regardless of the label. -/
private def constantSend (ι : Type) (b : Bool) : Protocol ι 3 where
  alice _ _ := .send b
  bob _ _ := .send b

private def rejected : Realization signature :=
  realize signature (fun _ ι _ => constantSend ι false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ι : Type) [Fintype ι],
    (∃ p : Protocol ι 3, Valid (R.readout () ι p)) ↔ Fintype.card ι ≤ 10

/-- Erasing the protocol leaves no rejecting direction even for two labels. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hv⟩ := (h (Fin 2)).mpr (by rw [Fintype.card_fin]; decide)
  change Valid (constantSend (Fin 2) false) at hv
  rcases hv.2.2 0 1 (by decide) with h01 | h10
  · have bad := h01 (fun _ => (false, false))
    exact (by decide : outputs (constantSend (Fin 2) false) 0 1
      (fun _ => (false, false)) ≠ (false, false)) bad
  · have bad := h10 (fun _ => (false, false))
    exact (by decide : outputs (constantSend (Fin 2) false) 1 0
      (fun _ => (false, false)) ≠ (false, false)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Unit, constantSend Unit false, constantSend Unit true, ?_⟩
  intro he
  have clash : Action.send false = Action.send true :=
    congrArg (fun p : Protocol Unit 3 => p.alice () 0) he
  cases clash

def sourceRegistration : Registration arena (type_of% @capacity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capacity, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capacity) (Realization signature) Unit Unit where
  unitName := .str ``capacity "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ p => p)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckCapacity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.ExactCheckCapacity
