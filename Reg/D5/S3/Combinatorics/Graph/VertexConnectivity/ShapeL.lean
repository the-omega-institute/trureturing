import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
import Reg.Support.DependentFamily

/-! The dependence of the composite-degree bound on the least prime divisor. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_minDegree vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ d => d.minFac + 1) (fun e => nomatch e)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {d : ℕ}, 2 ≤ d → ¬ Nat.Prime d →
    G.Connected → (∀ v, G.degree v = d) → ShapeL G U →
    R.readout () () d ≤ vertexConnectivity G

private theorem intervention_fails : ¬ arena.{u}.Law intervention := by
  intro h
  obtain ⟨G, U, adj, hshape, hconn, hreg, hκ⟩ := exists_degree_four_shapeL.{u}
  letI := adj
  have hbad : 4 ≤ vertexConnectivity G :=
    h (d := 4) (by decide) (by decide) hconn hreg hshape
  omega

def sourceRegistration : Registration arena.{u}
    (type_of% @minFac_add_one_le_vertexConnectivity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minFac_add_one_le_vertexConnectivity.{u}, intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨intervention, (fun other h => (h (Subsingleton.elim other role)).elim),
        rfl, intervention_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 4, 9, ?_⟩
    change Nat.minFac 4 + 1 ≠ Nat.minFac 9 + 1
    have h4 := (Nat.minFac_eq_two_iff 4).mpr (by decide)
    have h9 := (Nat.minFac_prime (n := 9) (by decide)).two_le
    have hnine : Nat.minFac 9 ≠ 2 := fun he => (by decide : ¬ 2 ∣ 9)
      ((Nat.minFac_eq_two_iff 9).mp he)
    omega

def connectivityBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@minFac_add_one_le_vertexConnectivity.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.connectivityBoundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.minFac + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 2) ⊕ Fin 3

private abbrev witnessSignature : Signature where
  Params := Unit
  State _ := SimpleGraph WitnessVertex.{u}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def witnessActual : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def witnessErased : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := witnessSignature.{u}
  Law R := ∃ (G : SimpleGraph WitnessVertex.{u}) (U : Finset WitnessVertex.{u})
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 4) ∧ R.readout () () G = 3

private theorem witnessErasedFails : ¬ witnessArena.{u}.Law witnessErased := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact (by decide : (0 : ℕ) ≠ 3) h

private theorem emptyGraphConnectivity :
    vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u}) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [SimpleGraph.minDegree_bot_eq_zero] using
    connectivity_le_minDegree (⊥ : SimpleGraph WitnessVertex.{u})

noncomputable def witnessFamily : Registration witnessArena.{u}
    (type_of% @exists_degree_four_shapeL.{u}) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨exists_degree_four_shapeL.{u}, witnessErased, witnessErasedFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨witnessErased, (fun other h => (h (Subsingleton.elim other role)).elim),
        rfl, witnessErasedFails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_four_shapeL.{u}
    refine ⟨(), G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, emptyGraphConnectivity]
    decide

noncomputable def degreeFourWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_degree_four_shapeL.{u}) (Realization witnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.degreeFourWitnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena.{u}⟩
  objectArena := .source ⟨witnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena.{u} ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev finsetReadoutSignature {P : Type*} (vertex : P → Type*) (output : P → Type*) :
    Signature where
  Params := P
  State p := Finset (vertex p)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := output
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem singleObservationSensitivity {A : Arena} (actual erased : Realization A.signature)
    (h : ¬ A.Law erased) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (ha : actual.anchor = erased.anchor) : Sensitivity A actual :=
  ⟨fun i => ⟨erased, fun j hj => (hj (Subsingleton.elim j i)).elim, ha, h⟩, isEmptyElim⟩

private abbrev cardSignature : Signature :=
  finsetReadoutSignature (P := Type u) id (fun _ => ℕ)

private def cardActual : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ A => A.card) (fun e => nomatch e)

private def cardErased : Realization cardSignature.{u} :=
  realize cardSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev cardArena : Arena where
  signature := cardSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {v : V}, v ∈ A →
    G.degree v ≤ R.readout () V A - 1 + (boundary G A).card

private theorem cardErasureFails : ¬ cardArena.{u}.Law cardErased := by
  intro h
  let V := ULift.{u} (Fin 2)
  let v : V := ⟨0⟩
  have hb : boundary (completeGraph V) (univ : Finset V) = ∅ := by
    ext x
    simp
  have he := h (G := completeGraph V) (A := univ) (v := v) (mem_univ v)
  simp [cardErased, realize, hb, V] at he

def cardFamily : Registration cardArena.{u}
    (type_of% @degree_le_card_erase_add_boundary.{u}) where
  actual := cardActual
  bridge := Iff.rfl
  variation := ⟨@degree_le_card_erase_add_boundary.{u}, cardErased, cardErasureFails⟩
  sensitivity := singleObservationSensitivity _ _ cardErasureFails rfl
  dependence := by
    intro _
    refine ⟨ULift.{u} (Fin 2), ∅, {⟨0⟩}, ?_⟩
    simp [cardActual, realize]

def degreeCardAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@degree_le_card_erase_add_boundary.{u}) (Realization cardSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.degreeCardUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena.{u}⟩
  objectArena := .source ⟨cardArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cardArena.{u} ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cardSignature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev membershipSignature : Signature :=
  finsetReadoutSignature (P := Type u) id (fun V => V → Prop)

private def membershipActual : Realization membershipSignature.{u} :=
  realize membershipSignature (fun _ _ U v => v ∈ U) (fun e => nomatch e)

private def membershipErased : Realization membershipSignature.{u} :=
  realize membershipSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev crossNeighborArena : Arena where
  signature := membershipSignature.{u}
  Law R := ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} {U : Finset V},
    ShapeL G U → ∀ v, ∃ w, G.Adj v w ∧ (R.readout () V U w ↔ v ∉ U)

private theorem membershipErasureFails : ¬ crossNeighborArena.{u}.Law membershipErased := by
  intro h
  obtain ⟨G, U, _, hshape, _, _, _⟩ := exists_degree_four_shapeL.{u}
  obtain ⟨_, _, v, hv, _⟩ := hshape.cross_nonempty
  obtain ⟨_, _, he⟩ := h hshape v
  exact (he.mpr hv : False)

def crossNeighborFamily : Registration crossNeighborArena.{u}
    (type_of% @ShapeL.cross_neighbor.{u}) where
  actual := membershipActual
  bridge := Iff.rfl
  variation := ⟨@ShapeL.cross_neighbor.{u}, membershipErased, membershipErasureFails⟩
  sensitivity := singleObservationSensitivity _ _ membershipErasureFails rfl
  dependence := by
    intro _
    let v : ULift.{u} (Fin 2) := ⟨0⟩
    refine ⟨ULift.{u} (Fin 2), ∅, {v}, ?_⟩
    intro h
    have he := congrFun h v
    change (v ∈ (∅ : Finset (ULift.{u} (Fin 2)))) = (v ∈ ({v} : Finset _)) at he
    simp at he

def crossNeighborAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ShapeL.cross_neighbor.{u}) (Realization membershipSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.crossNeighborUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.crossNeighborFamily
  realizationSource := none
  generated := false
  arena := .source ⟨crossNeighborArena.{u}⟩
  objectArena := .source ⟨crossNeighborArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source crossNeighborArena.{u} ⟨crossNeighborFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize membershipSignature (fun _ _ U v => v ∈ U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev eraseSignature : Signature :=
  finsetReadoutSignature (P := Σ V : Type u, DecidableEq V) Sigma.fst
    (fun p => p.1 → Finset p.1)

private def eraseActual : Realization eraseSignature.{u} :=
  realize eraseSignature (fun _ p A => @Finset.erase p.1 p.2 A) (fun e => nomatch e)

private def eraseErased : Realization eraseSignature.{u} :=
  realize eraseSignature (fun _ _ _ _ => ∅) (fun e => nomatch e)

private abbrev eraseArena : Arena where
  signature := eraseSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {A : Finset V},
    (∀ z ∈ boundary G A, z ∉ U) → ∀ {v : V}, v ∈ A →
    G.neighborFinset v ⊆ R.readout () ⟨V, inferInstance⟩ A v ∪
      (univ \ U).bipartiteAbove G.Adj v

private theorem eraseErasureFails : ¬ eraseArena.{u}.Law eraseErased := by
  intro h
  let V := ULift.{u} (Fin 2)
  let v : V := ⟨0⟩
  let w : V := ⟨1⟩
  have hbd : ∀ z ∈ boundary (completeGraph V) (univ : Finset V), z ∉ (univ : Finset V) := by
    intro z hz
    exact (mem_boundary.mp hz).1
  have hadj : (completeGraph V).Adj v w := by decide
  have hbad := h hbd (mem_univ v) (((completeGraph V).mem_neighborFinset v w).mpr hadj)
  simp [eraseErased, realize] at hbad

def eraseFamily : Registration eraseArena.{u}
    (type_of% @neighborFinset_subset_erase_union_crossing.{u}) where
  actual := eraseActual
  bridge := Iff.rfl
  variation := ⟨@neighborFinset_subset_erase_union_crossing.{u}, eraseErased, eraseErasureFails⟩
  sensitivity := singleObservationSensitivity _ _ eraseErasureFails rfl
  dependence := by
    intro _
    let V := ULift.{u} (Fin 2)
    let v : V := ⟨0⟩
    let w : V := ⟨1⟩
    refine ⟨⟨V, inferInstance⟩, ∅, {w}, ?_⟩
    intro h
    have he := congrFun h v
    change (∅ : Finset V).erase v = ({w} : Finset V).erase v at he
    have hne : v ∉ ({w} : Finset V) := by decide
    rw [Finset.erase_eq_of_notMem hne] at he
    simp at he

def neighborEraseAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@neighborFinset_subset_erase_union_crossing.{u}) (Realization eraseSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.neighborEraseUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.eraseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨eraseArena.{u}⟩
  objectArena := .source ⟨eraseArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source eraseArena.{u} ⟨eraseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize eraseSignature (fun _ p A => @Finset.erase p.1 p.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
