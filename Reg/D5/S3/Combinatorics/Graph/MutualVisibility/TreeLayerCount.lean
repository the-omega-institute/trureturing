import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCount

/-! The observed output is the coefficient at the supplied layer size. The
parameter retains the vertex type, instances and host graph. The law retains
its tree hypothesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCount

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer

universe u

noncomputable section

private abbrev TreeParameter :=
  Σ V : Type u, Σ _ : DecidableEq V, Σ _ : Fintype V, SimpleGraph V

private abbrev signature : Signature where
  Params := TreeParameter.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def coefficient (p : TreeParameter.{u}) (k : ℕ) : ℕ :=
  letI := p.2.1
  letI := p.2.2.1
  (smallLayerPolynomial p.1 + corePolynomial p.2.2.2).coeff k

private def layerCount (p : TreeParameter.{u}) (k : ℕ) : ℕ :=
  letI := p.2.1
  Nat.card (Layer p.2.2.2 k).ConnectedComponent

private def actual : Realization signature.{u} :=
  realize signature (fun _ p k => coefficient p k) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} [de : DecidableEq V] [ft : Fintype V]
    {H : SimpleGraph V} (_ : H.IsTree) (k : ℕ),
    Nat.card (Layer H k).ConnectedComponent = r.readout () ⟨V, de, ft, H⟩ k

private abbrev sourceScope : Prop :=
  type_of% (@layer_component_count_eq_coeff.{u})

private theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual := Iff.rfl

private def singletonGraph : SimpleGraph (ULift.{u} (Fin 1)) := ⊥

private theorem singletonTree : singletonGraph.{u}.IsTree := by
  constructor
  · constructor
    · intro a b
      rw [Subsingleton.elim b a]
  · exact SimpleGraph.isAcyclic_bot

private def singletonParameter : TreeParameter.{u} :=
  ⟨_, inferInstance, inferInstance, singletonGraph⟩

private theorem singleton_zero : layerCount singletonParameter.{u} 0 = 1 := by
  change Nat.card (Layer singletonGraph 0).ConnectedComponent = 1
  let p : LayerVertex singletonGraph 0 :=
    ⟨⟨∅, _root_.D5.S3.Combinatorics.Graph.MutualVisibility.visible_empty _⟩, rfl⟩
  have : Unique (Layer singletonGraph 0).ConnectedComponent := {
    default := (Layer singletonGraph 0).connectedComponentMk p
    uniq := fun c => by
      obtain ⟨q, rfl⟩ := Quot.exists_rep c
      have hq : q = p := Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp q.property))
      exact congrArg ((Layer singletonGraph 0).connectedComponentMk) hq }
  exact Nat.card_unique

private theorem singleton_two : layerCount singletonParameter.{u} 2 = 0 := by
  change Nat.card (Layer singletonGraph 2).ConnectedComponent = 0
  have h : IsEmpty (Layer singletonGraph 2).ConnectedComponent := ⟨fun c => by
    obtain ⟨q, _⟩ := Quot.exists_rep c
    have hc := Finset.card_le_univ q.val.val
    rw [q.property] at hc
    simp at hc⟩
  exact Nat.card_eq_zero.mpr (Or.inl h)

private def zero : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem zero_rejected : ¬ arena.{u}.Law zero := by
  intro h
  have e := h singletonTree.{u} 0
  change layerCount singletonParameter.{u} 0 = 0 at e
  rw [singleton_zero] at e
  exact Nat.one_ne_zero e

private theorem coefficient_eq_count (p : TreeParameter.{u}) (h : p.2.2.2.IsTree) (k : ℕ) :
    coefficient p k = layerCount p k := by
  let := p.2.1
  let := p.2.2.1
  exact (layer_component_count_eq_coeff h k).symm

def family : Registration arena.{u} sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp layer_component_count_eq_coeff, zero, zero_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zero, fun j h => (h (Subsingleton.elim j i)).elim, rfl, zero_rejected⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨singletonParameter, 0, 2, ?_⟩
    change coefficient singletonParameter 0 ≠ coefficient singletonParameter 2
    rw [coefficient_eq_count singletonParameter singletonTree 0,
      coefficient_eq_count singletonParameter singletonTree 2, singleton_zero, singleton_two]
    exact Nat.one_ne_zero

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@layer_component_count_eq_coeff.{u}) (Realization signature.{u}) Type Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayer.layer_component_count_eq_coeff
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCount.family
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
    (fun _ p k =>
      letI := p.2.1
      letI := p.2.2.1
      (smallLayerPolynomial p.1 + corePolynomial p.2.2.2).coeff k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCount
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.TreeLayerCount
