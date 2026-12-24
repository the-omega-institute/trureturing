import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected cardinality in the original-graph visibility maxima at the two orders. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signatureSeven : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Finset (Edge (k + 7))) (fun _ => ℕ)

def actualSeven : Realization signatureSeven :=
  realize signatureSeven (fun _ _ X => X.card) (fun a => nomatch a)

private def rejectedSeven : Realization signatureSeven :=
  realize signatureSeven (fun _ _ _ => 0) (fun a => nomatch a)

private theorem actualSeven_depends : ObservationalDependence signatureSeven actualSeven := by
  intro role
  cases role
  let e : Edge 67 := ⟨{0, 1}, by decide⟩
  refine ⟨60, ∅, {e}, ?_⟩
  simp [actualSeven, realize]

abbrev signatureEight : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Finset (Edge (k + 8))) (fun _ => ℕ)

def actualEight : Realization signatureEight :=
  realize signatureEight (fun _ _ X => X.card) (fun a => nomatch a)

private def rejectedEight : Realization signatureEight :=
  realize signatureEight (fun _ _ _ => 0) (fun a => nomatch a)

private theorem actualEight_depends : ObservationalDependence signatureEight actualEight := by
  intro role
  cases role
  let e : Edge 68 := ⟨{0, 1}, by decide⟩
  refine ⟨60, ∅, {e}, ?_⟩
  simp [actualEight, realize]

private theorem zero_cannot_attain {α : Type} {P : α → Prop} {maximum : ℕ}
    (hmax : 0 ≠ maximum) :
    ¬ IsGreatest {q : ℕ | ∃ X : α, 0 = q ∧ P X} maximum := by
  rintro ⟨⟨_, hcard, _⟩, _⟩
  exact hmax hcard

abbrev mutualSevenArena : Arena where
  signature := signatureSeven
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge (k + 7)), R.readout () k X = q ∧ MutualShortest X k}
      ((k + 7).choose 2 - k - 6)

private theorem mutualSeven_rejected : ¬ mutualSevenArena.Law rejectedSeven := by
  intro h
  exact zero_cannot_attain (by decide) (h 60 (by decide))

def mutualSevenSource : Registration mutualSevenArena (type_of% (@mutual_seven_exact)) where
  actual := actualSeven
  bridge := Iff.rfl
  variation := ⟨@mutual_seven_exact, rejectedSeven, mutualSeven_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualSevenArena.Law
    actualSeven rejectedSeven mutualSeven_rejected
  dependence := actualSeven_depends

def mutualSevenRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_seven_exact) (Realization signatureSeven) Unit Unit where
  unitName := Lean.Name.str ``mutual_seven_exact "__information_unit"
  realizationName := ``mutualSevenSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualSevenArena⟩
  objectArena := .source ⟨mutualSevenArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualSevenArena ⟨mutualSevenSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signatureSeven (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev outerSevenArena : Arena where
  signature := signatureSeven
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge (k + 7)), R.readout () k X = q ∧ OuterShortest X k}
      ((k + 7).choose 2 - k - 7)

private theorem outerSeven_rejected : ¬ outerSevenArena.Law rejectedSeven := by
  intro h
  exact zero_cannot_attain (by decide) (h 60 (by decide))

def outerSevenSource : Registration outerSevenArena (type_of% (@outer_seven_exact)) where
  actual := actualSeven
  bridge := Iff.rfl
  variation := ⟨@outer_seven_exact, rejectedSeven, outerSeven_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerSevenArena.Law
    actualSeven rejectedSeven outerSeven_rejected
  dependence := actualSeven_depends

def outerSevenRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_seven_exact) (Realization signatureSeven) Unit Unit where
  unitName := Lean.Name.str ``outer_seven_exact "__information_unit"
  realizationName := ``outerSevenSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerSevenArena⟩
  objectArena := .source ⟨outerSevenArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerSevenArena ⟨outerSevenSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signatureSeven (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev mutualEightArena : Arena where
  signature := signatureEight
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge (k + 8)), R.readout () k X = q ∧ MutualShortest X k}
      ((k + 8).choose 2 - k - 7)

private theorem mutualEight_rejected : ¬ mutualEightArena.Law rejectedEight := by
  intro h
  exact zero_cannot_attain (by decide) (h 60 (by decide))

def mutualEightSource : Registration mutualEightArena (type_of% (@mutual_eight_exact)) where
  actual := actualEight
  bridge := Iff.rfl
  variation := ⟨@mutual_eight_exact, rejectedEight, mutualEight_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualEightArena.Law
    actualEight rejectedEight mutualEight_rejected
  dependence := actualEight_depends

def mutualEightRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_eight_exact) (Realization signatureEight) Unit Unit where
  unitName := Lean.Name.str ``mutual_eight_exact "__information_unit"
  realizationName := ``mutualEightSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualEightArena⟩
  objectArena := .source ⟨mutualEightArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualEightArena ⟨mutualEightSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signatureEight (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev outerEightArena : Arena where
  signature := signatureEight
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge (k + 8)), R.readout () k X = q ∧ OuterShortest X k}
      ((k + 8).choose 2 - k - 7)

private theorem outerEight_rejected : ¬ outerEightArena.Law rejectedEight := by
  intro h
  exact zero_cannot_attain (by decide) (h 60 (by decide))

def outerEightSource : Registration outerEightArena (type_of% (@outer_eight_exact)) where
  actual := actualEight
  bridge := Iff.rfl
  variation := ⟨@outer_eight_exact, rejectedEight, outerEight_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerEightArena.Law
    actualEight rejectedEight outerEight_rejected
  dependence := actualEight_depends

def outerEightRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_eight_exact) (Realization signatureEight) Unit Unit where
  unitName := Lean.Name.str ``outer_eight_exact "__information_unit"
  realizationName := ``outerEightSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerEightArena⟩
  objectArena := .source ⟨outerEightArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerEightArena ⟨outerEightSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signatureEight (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
