import D5.S1.Words.PrefixWindowFibers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.PrefixWindowFibers

open _root_.D5.S1.Words.PrefixWindowFibers (fiber_card readPrefix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Parameters := Σ _ : Nat, Σ _ : Nat, Nat

private abbrev prefixSignature : Signature :=
  signature Parameters (fun p => Fin (p.2.1 + p.2.2) → Fin p.1)
    (fun p => Fin p.2.1 → Fin p.1)

private def actual : Realization prefixSignature :=
  realize prefixSignature (fun _ p word => @readPrefix (Fin p.1) p.2.1 p.2.2 word)
    (fun e => nomatch e)

private def erased : Realization prefixSignature :=
  realize prefixSignature (fun _ p word i =>
    ⟨0, Nat.zero_lt_of_lt (word (Fin.castAdd p.2.2 i)).isLt⟩)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := prefixSignature
  Law R := ∀ (q k r : Nat) (c : Fin k → Fin q),
    Nat.card {s : Fin (k + r) → Fin q // R.readout () ⟨q, k, r⟩ s = c} = q ^ r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let c : Fin 1 → Fin 2 := fun _ => 1
  let : IsEmpty {s : Fin (1 + 0) → Fin 2 // erased.readout () ⟨2, 1, 0⟩ s = c} :=
    ⟨fun s => (by decide : (0 : Fin 2) ≠ 1) (congrFun s.property (0 : Fin 1))⟩
  have law := h 2 1 0 c
  change Nat.card {s : Fin (1 + 0) → Fin 2 // erased.readout () ⟨2, 1, 0⟩ s = c} = 1 at law
  rw [Nat.card_of_isEmpty] at law
  exact Nat.zero_ne_one law

private theorem actual_dependence : ObservationalDependence prefixSignature actual := by
  intro role
  exact ⟨⟨2, 1, 0⟩, fun _ => 0, fun _ => 1,
    fun h => (by decide : (0 : Fin 2) ≠ 1) (congrFun h (0 : Fin 1))⟩

def family : Registration arena (type_of% @fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fiber_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiber_card) (Realization prefixSignature) Unit Unit where
  unitName := `D5.S1.Words.PrefixWindowFibers.fiber_card.__information_unit
  realizationName := `Reg.D5.S1.Words.PrefixWindowFibers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize prefixSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.PrefixWindowFibers
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.PrefixWindowFibers
