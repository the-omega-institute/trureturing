import D5.S3.Combinatorics.Graph.Hypercube
import D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.InformationTheory.Hamming
import Reg.Support.SingleDependentReadout

/-! The retained edge count as a readout of a spanning subgraph. -/

namespace Reg.D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube

open _root_.D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube
  (codimension_one_saturation)
open _root_.D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
open Classical

private abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun d => SimpleGraph (Fin d → Bool)) (fun _ => ℕ)

private def edgeCount (_ : Unit) (d : ℕ) (G : SimpleGraph (Fin d → Bool)) : ℕ :=
  G.edgeFinset.card

private def actual : Realization signature :=
  realize signature edgeCount (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization signature) : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    IsLeast
      {n : ℕ | ∃ G : SimpleGraph (Fin d → Bool),
        Maximal (fun H : SimpleGraph (Fin d → Bool) =>
          H ≤ hypercube d ∧ (hypercube (d - 1)).Free H) G ∧ R.readout () d G = n}
      (d * 2 ^ (d - 1) - (d + 1))

private abbrev arena : Arena := ⟨signature, law⟩

private theorem bridge : (type_of% @codimension_one_saturation) ↔ law actual := Iff.rfl

private theorem rejected_law : ¬ law rejected := by
  intro h
  obtain ⟨G, hG, hsize⟩ := (h 3 (by decide)).1
  change 0 = 8 at hsize
  exact (by decide : (0 : ℕ) ≠ 8) hsize

private theorem observes : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, ⊥, hypercube 1, ?_⟩
  simp only [actual, realize, edgeCount]
  have nonempty : hypercube 1 ≠ ⊥ := by
    intro h
    have hedge : (hypercube 1).Adj (fun _ => false) (fun _ => true) := by
      change hammingDist (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) = 1
      simp [hammingDist]
    simp only [h, SimpleGraph.bot_adj] at hedge
  intro h
  have hempty : (hypercube 1).edgeFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [← h]
    simp
  exact nonempty (SimpleGraph.edgeFinset_eq_empty.mp hempty)


def family : Registration arena (type_of% @codimension_one_saturation) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp codimension_one_saturation, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := observes

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@codimension_one_saturation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube.codimension_one_saturation.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature edgeCount (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube
