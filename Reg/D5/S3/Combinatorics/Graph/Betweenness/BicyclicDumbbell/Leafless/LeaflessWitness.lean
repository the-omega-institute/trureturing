import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Edge cardinality in the canonical attaining graph. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessWitness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MostafaBarbell MostafaLeafless MostafaPerfectReversal MostafaSpearmanGraph

private abbrev edgeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Sym2 (Fin n))) (fun _ => ℕ)

private def actual : Realization edgeSignature :=
  realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e)

private def zero : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev attainmentArena : Arena where
  signature := edgeSignature
  Law R :=
    ∀ {n : ℕ}, 10 ≤ n →
      (canonicalBarbell n).Connected ∧
      R.readout () n (canonicalBarbell n).edgeFinset = n + 1 ∧
      (∀ x, (canonicalBarbell n).degree x ≠ 1) ∧
      (∃ u v, TriangleBarbell (canonicalBarbell n) u v) ∧
      gamma (fun x => (canonicalBarbell n).degree x) (betweenness (canonicalBarbell n)) =
        (10 - (n : ℝ)) / ((n : ℝ) - 2)

private theorem zeroFails : ¬ attainmentArena.Law zero := by
  intro h
  have hcard : (0 : ℕ) = 10 + 1 := (h (n := 10) (by decide)).2.1
  omega

private theorem dependence : ObservationalDependence edgeSignature actual := by
  intro _
  refine ⟨10, ∅, {s(0, 1)}, ?_⟩
  simp [actual, realize]

def attainmentFamily : Registration attainmentArena
    (type_of% @canonicalBarbell_attains) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonicalBarbell_attains, zero, zeroFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    attainmentArena.Law actual zero zeroFails
  dependence := dependence

def attainmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonicalBarbell_attains) (Realization edgeSignature) Unit Unit where
  unitName := `MostafaLeafless.canonicalBarbell_attains.__information_unit
  realizationName := ``attainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessWitness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessWitness
