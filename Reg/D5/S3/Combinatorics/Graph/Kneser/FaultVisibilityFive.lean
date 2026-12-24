import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFive
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the two visibility maxima at order `k + 5`. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFive

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Finset (Edge (k + 5))) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev mutualArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 5)), R.readout () k X = q ∧ MutualShortest X k}
      ((k + 5).choose 2 - k - 4)

abbrev outerArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 5)), R.readout () k X = q ∧ OuterShortest X k}
      ((k + 5).choose 2 - k - 9)

private theorem rejected_law (visibility : (k : ℕ) → Finset (Edge (k + 5)) → Prop)
    (offset : ℕ) (hpositive : 0 < (60 + 5 : ℕ).choose 2 - 60 - offset) :
    ¬ (∀ (k : ℕ), 60 ≤ k →
      IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 5)), rejected.readout () k X = q ∧ visibility k X}
        ((k + 5).choose 2 - k - offset)) := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 60 (by decide)).1
  exact (Nat.ne_of_gt hpositive) hcard.symm

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge (60 + 5) := ⟨{0, 1}, by decide⟩
  refine ⟨60, ∅, {e}, ?_⟩
  simp [actual, realize]

def mutualSource : Registration mutualArena (type_of% (@mutual_five_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_five_exact, rejected,
    rejected_law (fun k X => MutualShortest X k) 4 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualArena.Law actual rejected
    (rejected_law (fun k X => MutualShortest X k) 4 (by decide))
  dependence := actual_depends

def mutualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_five_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_five_exact "__information_unit"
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
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFive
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

def outerSource : Registration outerArena (type_of% (@outer_five_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_five_exact, rejected,
    rejected_law (fun k X => OuterShortest X k) 9 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerArena.Law actual rejected
    (rejected_law (fun k X => OuterShortest X k) 9 (by decide))
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_five_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_five_exact "__information_unit"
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
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFive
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

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFive
