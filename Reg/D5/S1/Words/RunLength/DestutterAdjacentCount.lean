import D5.S1.Words.RunLength.DestutterAdjacentCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Words.RunLength.DestutterAdjacentCount

open _root_.D5.S1.Words.RunLength.DestutterAdjacentCount (length_destutter_eq_countP_adjacent_ne)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private abbrev signature : Signature where
  Params := Σ A : Type u, DecidableEq A
  State p := List p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := List p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p word => by
    letI : DecidableEq p.1 := p.2
    exact word.destutter (· ≠ ·)) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [eq : DecidableEq A] (word : List A),
    (R.readout () ⟨A, eq⟩ word).length =
      (word.zip word.tail).countP (fun pair => decide (pair.1 ≠ pair.2)) +
        (if word.isEmpty then 0 else 1)

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  let symbol : ULift.{u} Bool := ⟨false⟩
  have law := @h (ULift.{u} Bool) inferInstance [symbol]
  change 0 = 1 at law
  exact Nat.zero_ne_one law

private theorem actual_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let symbol : ULift.{u} Bool := ⟨false⟩
  refine ⟨⟨ULift.{u} Bool, inferInstance⟩, [], [symbol], ?_⟩
  change ([] : List (ULift.{u} Bool)) ≠ [symbol]
  decide

private theorem readout_sensitivity : Sensitivity arena.{u} actual.{u} := by
  constructor
  · intro i
    refine ⟨erased, ?_, rfl, erased_fails⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% @length_destutter_eq_countP_adjacent_ne.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@length_destutter_eq_countP_adjacent_ne.{u}, erased, erased_fails⟩
  sensitivity := readout_sensitivity
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@length_destutter_eq_countP_adjacent_ne.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Words.RunLength.DestutterAdjacentCount.length_destutter_eq_countP_adjacent_ne.__information_unit
  realizationName := `Reg.D5.S1.Words.RunLength.DestutterAdjacentCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.RunLength.DestutterAdjacentCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]


end Reg.D5.S1.Words.RunLength.DestutterAdjacentCount
