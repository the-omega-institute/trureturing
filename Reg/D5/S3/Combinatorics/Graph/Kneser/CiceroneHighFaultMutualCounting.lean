import D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the exact threshold-two counting theorem. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser (Vertex)
open _root_.D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Vertex n 2)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n r : ℕ) (_hn : 7 ≤ n) (_hr : 2 * r + 3 ≤ n),
    IsGreatest
      {q : ℕ | ∃ X : Finset (Vertex n 2), R.readout () n X = q ∧
        ∀ T : Finset (Fin n), T.card = 3 →
          2 ≤ (X.filter (fun e => e.val ⊆ T)).card →
          (X.filter (fun e => Disjoint e.val T)).card ≤ r}
      (mutualValue n r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 7 0 (by decide) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ mutualValue 7 0) hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Vertex 7 2 := ⟨{0, 1}, by decide⟩
  refine ⟨7, ∅, {e}, ?_⟩
  simp [actual, realize]

def source : Registration arena (type_of% (@mutual_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_exact, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := actual_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting.mutual_exact
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
