import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the variable-degree outer visibility maximum. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℕ)
    (fun p => Finset (Edge p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d k : ℕ}, 4 ≤ d → 6 * d + 24 < n →
    d * n / 2 - 3 * d ≤ k → k < (d + 1) * n / 2 - 3 * (d + 1) →
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    IsGreatest {s : ℕ | ∃ X : Finset (Edge n),
      R.readout () ⟨n, d, k⟩ X = s ∧ OuterShortest X k}
      (n.choose 2 - (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h (n := 49) (d := 4) (k := 86)
    (by decide) (by decide) (by decide) (by decide)).1
  change 0 = 1076 at hcard
  exact Nat.noConfusion hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge 49 := ⟨{0, 1}, by decide⟩
  refine ⟨⟨49, 4, 86⟩, ∅, {e}, ?_⟩
  simp [actual, realize]

def outerSource : Registration arena (type_of% (@VariableDegree.outerShortest_variableDegree_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@VariableDegree.outerShortest_variableDegree_exact, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@VariableDegree.outerShortest_variableDegree_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``VariableDegree.outerShortest_variableDegree_exact "__information_unit"
  realizationName := ``outerSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨outerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree
