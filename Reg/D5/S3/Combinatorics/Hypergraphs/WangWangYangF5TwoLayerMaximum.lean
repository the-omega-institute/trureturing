import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum
import Reg.Support.SingleDependentReadout

/-! The colored-edge total as an observation on pairs of layers at each order. -/

namespace Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum

open _root_.D5.S3.Combinatorics.Hypergraphs.ZhangThresholdIndependenceRefutation (KHypergraph)
open _root_.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation (HasTwoColoredF5)
open _root_.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum (two_layer_maximum)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Fin 2 → KHypergraph 3 (Fin n)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ H => ∑ i, (H i).edges.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 6 ≤ n →
    IsGreatest {m : ℕ | ∃ H : Fin 2 → KHypergraph 3 (Fin n), ¬ HasTwoColoredF5 H ∧
      R.readout () n H = m} (n.choose 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, htotal⟩ := (h (n := 6) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ (6 : ℕ).choose 3) htotal

private def emptyLayers : Fin 2 → KHypergraph 3 (Fin 6) :=
  fun _ => ⟨∅, by simp⟩

private def completeFirstLayer : Fin 2 → KHypergraph 3 (Fin 6) :=
  Fin.cases
    ⟨(Finset.univ : Finset (Fin 6)).powersetCard 3, fun _ he => (Finset.mem_powersetCard.mp he).2⟩
    (fun _ => ⟨∅, by simp⟩)

def sourceRegistration : Registration arena (type_of% @two_layer_maximum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_layer_maximum, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨6, emptyLayers, completeFirstLayer, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_layer_maximum) (Realization signature) Unit Unit where
  unitName :=
    (`D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum.two_layer_maximum).str
      "__information_unit"
  realizationName :=
    (`Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum).str "sourceRegistration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => ∑ i, (H i).edges.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum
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

end Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum
