import D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the lower bound on the finite host order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity

open _root_.D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Bool)

private def thresholdDecision (size : ℕ) : Decidable (2 ≤ size) :=
  match size with
  | 0 => isFalse (by omega)
  | 1 => isFalse (by omega)
  | n + 2 => isTrue (by omega)

private def actual : Realization signature :=
  realize signature
    (fun _ _ size => @decide (2 ≤ size) (thresholdDecision size))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (hn : 3 ≤ n) (cycle : Bool),
    ∃ (V : Type) (finite : Fintype V) (G : OrientedGraph V),
      letI := finite
      R.readout () () (Fintype.card V) = true ∧
        (∀ v, 0 < copyDegree (pattern hn cycle) G v) ∧
        Function.Injective (copyDegree (pattern hn cycle) G)

private theorem bridge : (type_of% (@exists_irregular_host)) ↔ arena.Law actual := by
  simp only [actual, realize, decide_eq_true_eq]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, finite, G, hsize, _, _⟩ := h 3 (by decide) false
  change false = true at hsize
  exact Bool.noConfusion hsize

private theorem dependence : ObservationalDependence signature actual :=
  fun _ => ⟨(), 2, 1, by
    change true ≠ false
    decide⟩

def family : Registration arena (type_of% (@exists_irregular_host)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp exists_irregular_host, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_irregular_host) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity.exists_irregular_host.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ size => @decide (2 ≤ size) (thresholdDecision size))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.InducedExactness.DovzhenokOrientedIrregularity
