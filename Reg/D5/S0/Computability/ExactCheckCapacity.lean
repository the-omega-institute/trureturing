import D5.S0.Computability.ExactCheckCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe validity of the proposed protocol before existential quantification. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.ExactCheckCapacity

open _root_.D5.S0.Computability.ExactCheckProtocol
open _root_.D5.S0.Computability.ExactCheckCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Type
    (fun ι => Protocol ι 3) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ p => @decide (Valid p) (Classical.propDecidable _))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ι : Type) [Fintype ι],
    (∃ p : Protocol ι 3, R.readout () ι p = true) ↔ Fintype.card ι ≤ 10

private theorem source_iff : (type_of% @capacity) ↔ arena.Law actual := by
  simp [arena, actual, realize]

/-- Accepting every proposed protocol would allow eleven labels. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad : Fintype.card (Fin 11) ≤ 10 :=
    (h (Fin 11)).mp ⟨decoded (fun _ _ => 0), rfl⟩
  rw [Fintype.card_fin] at bad
  exact (by decide : ¬ (11 : ℕ) ≤ 10) bad

/-- With both parties always sending the outputs ignore both input labels.
Diagonal acceptance would then contradict off-diagonal rejection. -/
private def constantProtocol : Protocol (Fin 10) 3 := decoded (fun _ _ => 0)

private theorem constant_invalid : ¬ Valid constantProtocol := by
  intro h
  let z : Noise 3 := fun _ => (false, false)
  have pass (i j : Fin 10) : outputs constantProtocol i j z = (true, true) :=
    h.2.1 0 z
  rcases h.2.2 0 1 (by decide) with h01 | h10
  · exact Bool.noConfusion (congrArg Prod.fst ((pass 0 1).symm.trans (h01 z)))
  · exact Bool.noConfusion (congrArg Prod.fst ((pass 1 0).symm.trans (h10 z)))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Fin 10, decoded tenRows, constantProtocol, ?_⟩
  classical
  change decide (Valid (decoded tenRows)) ≠ decide (Valid constantProtocol)
  intro heq
  have hyes := decide_eq_true ten_labels_valid
  exact constant_invalid (of_decide_eq_true (heq.symm.trans hyes))

def sourceRegistration : Registration arena (type_of% @capacity) where
  actual := actual
  bridge := source_iff
  variation := ⟨source_iff.mp (@capacity), rejected, rejected_law⟩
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
    (realize signature (fun _ _ p => @decide (Valid p) (Classical.propDecidable _))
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
      path := #["body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Computability.ExactCheckCapacity
