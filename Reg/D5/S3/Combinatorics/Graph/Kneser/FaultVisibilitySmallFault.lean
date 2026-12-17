import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySmallFault
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the two visibility maxima below the order cutoff. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySmallFault

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.SmallFault
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => Finset (Edge p.2)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev mutualArena : Arena where
  signature := signature
  Law R := ∀ (k n : ℕ), k + 9 ≤ n → n ≤ 2 * k + 5 →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), R.readout () ⟨k, n⟩ X = q ∧ MutualShortest X k}
      (n.choose 2 - k - 7)

abbrev outerArena : Arena where
  signature := signature
  Law R := ∀ (k n : ℕ), k + 9 ≤ n → n ≤ 2 * k + 5 →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), R.readout () ⟨k, n⟩ X = q ∧ OuterShortest X k}
      (n.choose 2 - k - 7)

private theorem rejected_law (visibility : (k n : ℕ) → Finset (Edge n) → Prop) :
    ¬ (∀ (k n : ℕ), k + 9 ≤ n → n ≤ 2 * k + 5 →
      IsGreatest {q : ℕ | ∃ X : Finset (Edge n), rejected.readout () ⟨k, n⟩ X = q ∧ visibility k n X}
        (n.choose 2 - k - 7)) := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 4 13 (by decide) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ (13 : ℕ).choose 2 - 4 - 7) hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge 13 := ⟨{0, 1}, by decide⟩
  refine ⟨⟨4, 13⟩, ∅, {e}, ?_⟩
  simp [actual, realize]

def mutualSource : Registration mutualArena (type_of% (@mutual_small_fault_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_small_fault_exact, rejected,
    rejected_law (fun k _ X => MutualShortest X k)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualArena.Law actual rejected
    (rejected_law (fun k _ X => MutualShortest X k))
  dependence := actual_depends

def mutualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_small_fault_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_small_fault_exact "__information_unit"
  realizationName := ``mutualSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualArena⟩
  objectArena := .source ⟨mutualArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualArena ⟨mutualSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySmallFault
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the four theorem binders and select X.card in the attainment predicate.
      path := #["body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outerSource : Registration outerArena (type_of% (@outer_small_fault_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_small_fault_exact, rejected,
    rejected_law (fun k _ X => OuterShortest X k)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerArena.Law actual rejected
    (rejected_law (fun k _ X => OuterShortest X k))
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_small_fault_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_small_fault_exact "__information_unit"
  realizationName := ``outerSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerArena⟩
  objectArena := .source ⟨outerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerArena ⟨outerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySmallFault
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the four theorem binders and select X.card in the attainment predicate.
      path := #["body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySmallFault
