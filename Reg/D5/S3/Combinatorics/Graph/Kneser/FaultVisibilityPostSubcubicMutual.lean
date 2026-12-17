import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityPostSubcubicMutual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the mutual maximum on the two-center matching interval. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityPostSubcubicMutual

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => Finset (Edge p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev matchingArena : Arena where
  signature := signature
  Law R := ∀ (n k : ℕ), 100 ≤ n → 2 * n - 9 ≤ k → k ≤ 2 * n - 13 + (n - 2) / 2 →
    IsGreatest
      {q : ℕ | ∃ X : Finset (Edge n), R.readout () ⟨n, k⟩ X = q ∧ MutualShortest X k}
      (n.choose 2 - (k + 10))

private theorem rejected_law : ¬ matchingArena.Law rejected := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 100 191 (by decide) (by decide) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ 4749) hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge 100 := ⟨{0, 1}, by decide⟩
  refine ⟨⟨100, 191⟩, ∅, {e}, ?_⟩
  simp [actual, realize]

def matchingSource : Registration matchingArena (type_of% (@mutual_two_center_matching_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_two_center_matching_exact, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity matchingArena.Law actual rejected
    rejected_law
  dependence := actual_depends

def matchingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_two_center_matching_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_two_center_matching_exact "__information_unit"
  realizationName := ``matchingSource
  realizationSource := none
  generated := false
  arena := .source ⟨matchingArena⟩
  objectArena := .source ⟨matchingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source matchingArena ⟨matchingSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityPostSubcubicMutual
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the five theorem binders and select X.card in the attainment predicate.
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityPostSubcubicMutual
