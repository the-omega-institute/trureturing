import D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure

universe u

noncomputable section

abbrev matchedVertexSignature : Signature where
  Params := Σ V : Type u, SimpleGraph V
  State p := p.2.Subgraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def matchedVertexActual : Realization matchedVertexSignature.{u} :=
  realize matchedVertexSignature (fun _ _ M => M.verts.ncard) (fun e => nomatch e)

private def matchedVertexRejected : Realization matchedVertexSignature.{u} :=
  realize matchedVertexSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev matchedVertexArena : Arena where
  signature := matchedVertexSignature.{u}
  Law R := ∀ {V : Type u} [Finite V] {H : SimpleGraph V} {M : H.Subgraph},
    M.IsMatching → R.readout () ⟨V, H⟩ M = 2 * M.edgeSet.ncard

private theorem matchedVertexRejectedLaw : ¬ matchedVertexArena.{u}.Law matchedVertexRejected := by
  intro h
  let V := ULift.{u} (Fin 1)
  let H : SimpleGraph V := ⊥
  have hm : (⊥ : H.Subgraph).IsMatching := by simp [Subgraph.IsMatching]
  simpa [matchedVertexRejected, realize] using @h V inferInstance H ⊥ hm

private theorem matchedVertexDependence :
    ObservationalDependence matchedVertexSignature.{u} matchedVertexActual := by
  intro i
  let V := ULift.{u} (Fin 1)
  let H : SimpleGraph V := ⊥
  refine ⟨⟨V, H⟩, ⊥, ⊤, ?_⟩
  simp [V, matchedVertexActual, realize]

private theorem singleRoleSensitivity {A : Arena.{_, _, 0, _, 0}}
    [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    {actual bad : Realization A.signature} (hrejected : ¬ A.Law bad) :
    Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨bad, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, hrejected⟩
    funext a
    exact (isEmptyElim a)
  · intro a
    exact (isEmptyElim a)

def matchingCountFamily :
    Registration matchedVertexArena.{u} (type_of% @matching_verts_ncard.{u}) where
  actual := matchedVertexActual
  bridge := Iff.rfl
  variation := ⟨@matching_verts_ncard.{u}, matchedVertexRejected, matchedVertexRejectedLaw⟩
  sensitivity := singleRoleSensitivity matchedVertexRejectedLaw
  dependence := matchedVertexDependence

abbrev deletionSizeSignature : Signature where
  Params := Type u
  State V := Set V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def deletionSizeActual : Realization deletionSizeSignature.{u} :=
  realize deletionSizeSignature (fun _ _ A => A.ncard) (fun e => nomatch e)

private def deletionSizeRejected (m : ℕ) : Realization deletionSizeSignature.{u} :=
  realize deletionSizeSignature (fun _ _ _ => m) (fun e => nomatch e)

private theorem deletionSizeDependence :
    ObservationalDependence deletionSizeSignature.{u} deletionSizeActual := by
  intro i
  refine ⟨ULift.{u} (Fin 1), ∅, Set.univ, ?_⟩
  simp [deletionSizeActual, realize]

abbrev tightCountArena : Arena where
  signature := deletionSizeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (M : H.Subgraph), M.IsMatching → M.edgeSet.ncard = k →
    (∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k) →
    2 ≤ Fintype.card V - 2 * k →
    ∃ A : Set V, ((⊤ : H.Subgraph).deleteVerts A).coe.oddComponents.ncard =
      R.readout () V A + (Fintype.card V - 2 * k)

private theorem botMatchingEdgeCount {V : Type u} (N : (⊥ : SimpleGraph V).Subgraph) :
    N.edgeSet.ncard = 0 := by
  have h : N.edgeSet = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun e he => by
      have := N.edgeSet_subset he
      simp at this
  rw [h, Set.ncard_empty]

private theorem tightRejectedLaw : ¬ tightCountArena.{u}.Law (deletionSizeRejected 1) := by
  intro h
  let V := ULift.{u} (Fin 2)
  have hm : (⊥ : (⊥ : SimpleGraph V).Subgraph).IsMatching := by
    simp [Subgraph.IsMatching]
  obtain ⟨A, hA⟩ := h (V := V) (k := 0) ⊥ ⊥ hm
    (botMatchingEdgeCount _) (fun N _ => (botMatchingEdgeCount N).le) (by simp [V])
  let H := ((⊤ : (⊥ : SimpleGraph V).Subgraph).deleteVerts A).coe
  have hSurj : Function.Surjective H.connectedComponentMk := Quot.mk_surjective
  have hcount : H.oddComponents.ncard ≤ 2 := calc
    _ ≤ Nat.card H.ConnectedComponent :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    _ ≤ Nat.card ((⊤ : (⊥ : SimpleGraph V).Subgraph).deleteVerts A).verts :=
      Nat.card_le_card_of_surjective _ hSurj
    _ ≤ Nat.card V := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = 2 := by simp [V]
  change H.oddComponents.ncard = _ at hA
  have hcard : Fintype.card V = 2 := by simp [V]
  simp [deletionSizeRejected, realize, hcard] at hA
  omega

def tightCountFamily :
    Registration tightCountArena.{u} (type_of% @exists_tight_odd_components.{u}) where
  actual := deletionSizeActual
  bridge := Iff.rfl
  variation := ⟨@exists_tight_odd_components.{u}, deletionSizeRejected 1, tightRejectedLaw⟩
  sensitivity := singleRoleSensitivity tightRejectedLaw
  dependence := deletionSizeDependence

abbrev barrierArena : Arena where
  signature := deletionSizeSignature.{u}
  Law R := ∀ {V : Type u} {H : SimpleGraph V} [Fintype V] {k : ℕ}
    (M : H.Subgraph), M.IsMatching → M.edgeSet.ncard = k →
    (∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ k) →
    2 ≤ Fintype.card V - 2 * k →
    SimultaneousExposure H k 1 → SimultaneousExposure H k 2 →
    ∃ A : Set V, R.readout () V A = k ∧ H.IsIndepSet Aᶜ ∧
      ∀ N : H.Subgraph, N.IsMatching → N.edgeSet.ncard = k →
        A ⊆ N.verts ∧ ∀ ⦃x y : V⦄, N.Adj x y → (x ∈ A ↔ y ∉ A)

private theorem barrierRejectedLaw : ¬ barrierArena.{u}.Law (deletionSizeRejected 1) := by
  intro h
  let V := ULift.{u} (Fin 2)
  let H : SimpleGraph V := ⊥
  have hm : (⊥ : H.Subgraph).IsMatching := by simp [Subgraph.IsMatching]
  have hexposure (r : ℕ) : SimultaneousExposure H 0 r := by
    intro T hT _
    exact ⟨⊥, hm, botMatchingEdgeCount _, by simp [hT]⟩
  obtain ⟨A, hA, _, _⟩ := h (V := V) (H := H) (k := 0) ⊥ hm (botMatchingEdgeCount _)
    (fun N _ => (botMatchingEdgeCount N).le) (by simp [V]) (hexposure 1) (hexposure 2)
  simp [deletionSizeRejected, realize] at hA

def barrierFamily :
    Registration barrierArena.{u} (type_of% @exists_barrier_of_exposure.{u}) where
  actual := deletionSizeActual
  bridge := Iff.rfl
  variation := ⟨@exists_barrier_of_exposure.{u}, deletionSizeRejected 1, barrierRejectedLaw⟩
  sensitivity := singleRoleSensitivity barrierRejectedLaw
  dependence := deletionSizeDependence

def matchingCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@matching_verts_ncard.{u}) (Realization matchedVertexSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.matchingCountUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.matchingCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨matchedVertexArena.{u}⟩
  objectArena := .source ⟨matchedVertexArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source matchedVertexArena.{u} ⟨matchingCountFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matchedVertexSignature.{u} (fun _ _ M => M.verts.ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tightCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_tight_odd_components.{u}) (Realization deletionSizeSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.tightCountUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.tightCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tightCountArena.{u}⟩
  objectArena := .source ⟨tightCountArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source tightCountArena.{u} ⟨tightCountFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize deletionSizeSignature.{u} (fun _ _ A => A.ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def barrierRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_barrier_of_exposure.{u}) (Realization deletionSizeSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.barrierUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure.barrierFamily
  realizationSource := none
  generated := false
  arena := .source ⟨barrierArena.{u}⟩
  objectArena := .source ⟨barrierArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source barrierArena.{u} ⟨barrierFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize deletionSizeSignature.{u} (fun _ _ A => A.ncard)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
