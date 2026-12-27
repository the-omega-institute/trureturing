import D5.S0.Computability.ExactCheckProtocol
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the protocol obtained by decoding the two parties' rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.ExactCheckProtocol

open _root_.D5.S0.Computability.ExactCheckProtocol
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- Replacing every symbol by S00 makes both parties send in every round. -/
private def erased (ι : Type) (d : ℕ) : ι → Row d := fun _ _ => 0

private theorem different :
    decoded tenRows ≠ decoded (erased (Fin 10) 3) := by
  intro h
  have clash : Action.listen false = Action.send false :=
    congrArg (fun p : Protocol (Fin 10) 3 => p.bob 0 2) h
  cases clash

namespace CompatibleRows

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : Type, ℕ)
    (fun p => p.1 → Row p.2) (fun p => Protocol p.1 p.2)

private def actual : Realization signature :=
  realize signature (fun _ _ w => decoded w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => decoded (erased p.1 p.2)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} {d : ℕ} (p : Protocol ι d),
    Valid p ↔ ∃ w : ι → Row d,
      R.readout () ⟨ι, d⟩ w = p ∧ Function.Injective w ∧ Family w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, he, _, _⟩ := (h (decoded tenRows)).mp ten_labels_valid
  exact different he.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨Fin 10, 3⟩, tenRows, erased (Fin 10) 3, different⟩

def sourceRegistration : Registration arena (type_of% @valid_iff_compatible_rows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@valid_iff_compatible_rows, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@valid_iff_compatible_rows) (Realization signature) Unit Unit where
  unitName := .str ``valid_iff_compatible_rows "__information_unit"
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
  readout := some (realize signature (fun _ _ w => decoded w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckProtocol
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompatibleRows

namespace TenLabels

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Fin 10 → Row 3) (fun _ => Protocol (Fin 10) 3)

private def actual : Realization signature :=
  realize signature (fun _ _ w => decoded w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => decoded (erased (Fin 10) 3)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := Valid (R.readout () () tenRows)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  change Valid (decoded (erased (Fin 10) 3)) at h
  let z : Noise 3 := fun _ => (false, false)
  have pass (i j : Fin 10) :
      outputs (decoded (erased (Fin 10) 3)) i j z = (true, true) := h.2.1 0 z
  rcases h.2.2 0 1 (by decide) with h01 | h10
  · exact Bool.noConfusion (congrArg Prod.fst ((pass 0 1).symm.trans (h01 z)))
  · exact Bool.noConfusion (congrArg Prod.fst ((pass 1 0).symm.trans (h10 z)))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), tenRows, erased (Fin 10) 3, different⟩

def sourceRegistration : Registration arena (type_of% @ten_labels_valid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ten_labels_valid, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ten_labels_valid) (Realization signature) Unit Unit where
  unitName := .str ``ten_labels_valid "__information_unit"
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
  readout := some (realize signature (fun _ _ w => decoded w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckProtocol
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TenLabels

end Reg.D5.S0.Computability.ExactCheckProtocol
