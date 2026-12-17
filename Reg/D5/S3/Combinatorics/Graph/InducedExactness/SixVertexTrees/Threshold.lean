import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registration for the order bound on exact hosts of the three six-vertex trees. -/

namespace Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold

open _root_.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
open _root_.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold
open _root_.D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation (Exact)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Pattern (fun _ => Nat) (fun _ => Bool)

-- The source audit inspects the decision procedure as well as its proposition.
private def leDecision (n : Nat) : (k : Nat) → Decidable (n ≤ k) := by
  induction n with
  | zero => exact fun k => .isTrue (Nat.zero_le k)
  | succ n smaller =>
    intro k
    cases k with
    | zero => exact .isFalse (Nat.not_succ_le_zero n)
    | succ k =>
      exact match smaller k with
      | .isTrue h => .isTrue (Nat.succ_le_succ h)
      | .isFalse h => .isFalse (fun h' => h (Nat.le_of_succ_le_succ h'))

def actual : Realization signature :=
  realize signature
    (fun _ _ n => @decide (n ≤ 15) (leDecision n 15))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : Pattern, (∃ G : SimpleGraph (Fin 15), Exact p.graph G) ∧
      ∀ (n : Nat) (G : SimpleGraph (Fin n)), Exact p.graph G → R.readout () p n = true

private theorem bridge :
    (type_of% (@exact_threshold)) ↔ arena.Law actual := by
  simp only [actual, realize, decide_eq_true_eq]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, hG⟩ := (exact_threshold .broom).1
  have impossible : false = true := (h .broom).2 15 G hG
  cases impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨.broom, 15, 16, ?_⟩
  change @decide (15 ≤ 15) (leDecision 15 15) ≠ @decide (16 ≤ 15) (leDecision 16 15)
  decide

def source_registration : Registration arena (type_of% (@exact_threshold)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp exact_threshold, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_threshold) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => @decide (n ≤ 15) (leDecision n 15))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- The right conjunct ends in `n ≤ 15`, with `n` as the left operand.
      path := #["body", "arg", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Threshold
