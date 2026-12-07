import D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound registration of the dimension cutoff in the hypercube classification. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open _root_.D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def cutoffDecision (d : ℕ) : Decidable (d ≤ 3) :=
  match d with
  | .zero => isTrue (by decide)
  | .succ .zero => isTrue (by decide)
  | .succ (.succ .zero) => isTrue (by decide)
  | .succ (.succ (.succ .zero)) => isTrue (by decide)
  | .succ (.succ (.succ (.succ n))) =>
      isFalse (by
        simp only [Nat.succ_le_succ_iff]
        exact Nat.not_succ_le_zero n)

private def actual : Realization signature :=
  realize signature
    (fun _ _ d => @decide (d ≤ 3) (cutoffDecision d))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ d : ℕ, 1 ≤ d → (WellTotallyDominated (hypercube d) ↔ 1 ≤ d ∧ R.readout () () d = true)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hd : 1 ≤ (1 : ℕ) := by decide
  have h₁ := (hypercube_wellTotallyDominated_iff 1 hd).mpr (by decide)
  exact Bool.noConfusion ((h 1 hd).mp h₁).2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 4, ?_⟩
  change true ≠ false
  decide

def sourceRegistration : Registration arena (type_of% hypercube_wellTotallyDominated_iff) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [actual, realize, decide_eq_true_eq] using
    hypercube_wellTotallyDominated_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    hypercube_wellTotallyDominated_iff (Realization signature) Unit Unit where
  unitName := .str ``hypercube_wellTotallyDominated_iff "__information_unit"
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
    (realize signature
      (fun _ _ d => @decide (d ≤ 3) (cutoffDecision d))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination
