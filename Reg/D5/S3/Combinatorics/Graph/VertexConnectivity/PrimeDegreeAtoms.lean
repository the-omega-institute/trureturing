import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

/-! Source-bound audits for atom coverage and boundary counts in finite graphs. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility
  (connectivity_le_minDegree minDegree_le_connectivity vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

universe u

private abbrev Carrier := Σ V : Type u, Σ _ : Fintype V, DecidableEq V

private abbrev signature : Signature where
  Params := Carrier.{u}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e)

private def zero : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}, G.Connected → (∀ v, G.degree v = d) →
      d.Prime → R.readout () ⟨V, inferInstance, inferInstance⟩ G < d →
      ∀ {r₁ r₂ : G.edgeSet}, EdgeOrbitCover r₁ r₂ → ∀ v : V, AtomCovered G v

private abbrev Vertices := ULift.{u} (Fin 3)

private abbrev triangle : SimpleGraph Vertices.{u} := ⊤

private def representative : triangle.{u}.edgeSet := ⟨s(⟨0⟩, ⟨1⟩), by decide⟩

private theorem triangleCover : EdgeOrbitCover representative.{u} representative.{u} := by
  rintro ⟨edge, hedge⟩
  left
  revert hedge
  refine Sym2.inductionOn edge ?_
  intro x y hxy
  have hxy' : x ≠ y := hxy
  let first := Equiv.swap (⟨0⟩ : Vertices.{u}) x
  have hx : first ⟨0⟩ = x := Equiv.swap_apply_left _ _
  have hfirst : x ≠ first ⟨1⟩ := by
    intro h
    have h01 : (⟨0⟩ : Vertices.{u}) ≠ ⟨1⟩ := by decide
    exact h01 (first.injective (hx.trans h))
  let perm := first.trans (Equiv.swap (first ⟨1⟩) y)
  have hpx : perm ⟨0⟩ = x := by
    change Equiv.swap (first ⟨1⟩) y (first ⟨0⟩) = x
    rw [hx, Equiv.swap_apply_of_ne_of_ne hfirst hxy']
  have hpy : perm ⟨1⟩ = y := Equiv.swap_apply_left _ _
  let f : triangle.{u} ≃g triangle.{u} :=
    { toEquiv := perm
      map_rel_iff' := by
        intro a b
        change (perm a ≠ perm b) ↔ (a ≠ b)
        exact not_congr perm.injective.eq_iff }
  refine ⟨f, Subtype.ext ?_⟩
  change s(perm ⟨0⟩, perm ⟨1⟩) = s(x, y)
  rw [hpx, hpy]

private theorem triangleDegree : ∀ v : Vertices.{u}, triangle.degree v = 2 := by
  decide +kernel

/-- Lowering the connectivity readout to zero admits the complete graph on three
vertices into the hypotheses. Every nonempty vertex set in that graph has empty opposite. -/
private theorem rejectsZero : ¬ arena.{u}.Law zero.{u} := by
  intro h
  obtain ⟨A, hA, _⟩ :=
    @h Vertices.{u} inferInstance inferInstance triangle.{u} inferInstance 2
      SimpleGraph.connected_top triangleDegree (by decide) (by decide)
      representative representative triangleCover ⟨0⟩
  obtain ⟨v, hv⟩ := hA.1.2.1
  obtain ⟨w, hw⟩ := hA.1.1
  apply mem_opposite.mp hv
  apply mem_closure.mpr
  by_cases hwv : w = v
  · exact Or.inl (hwv ▸ hw)
  · exact Or.inr ⟨w, hw, hwv⟩

private abbrev edgeless : SimpleGraph Vertices.{u} := ⊥

private theorem edgelessConnectivity : vertexConnectivity edgeless.{u} = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [edgeless, SimpleGraph.minDegree_bot_eq_zero] using
    connectivity_le_minDegree edgeless.{u}

private theorem depends : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨⟨Vertices.{u}, inferInstance, inferInstance⟩, triangle.{u}, edgeless.{u}, ?_⟩
  change vertexConnectivity triangle.{u} ≠ vertexConnectivity edgeless.{u}
  have hlower : triangle.{u}.minDegree ≤ vertexConnectivity triangle.{u} := by
    apply minDegree_le_connectivity
    intro C _ x y
    by_cases hxy : x = y
    · exact hxy ▸ Reachable.refl x
    · exact (show (triangle.induce {v | v ∉ C}).Adj x y from
        fun he => hxy (Subtype.ext he)).reachable
  obtain ⟨v, hv⟩ := triangle.{u}.exists_minimal_degree_vertex
  have hd : triangle.{u}.minDegree = 2 := hv.trans (triangleDegree v)
  rw [edgelessConnectivity]
  omega

noncomputable def atomCoverEvidence : Registration arena.{u} (type_of% @atom_cover.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@atom_cover.{u}, zero, rejectsZero⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zero, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejectsZero⟩
    · intro e
      exact nomatch e
  dependence := depends

noncomputable def atomCoverBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@atom_cover.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms.atom_cover.__information_unit
  realizationName := ``atomCoverEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨atomCoverEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev factorArena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cover : ∀ v : V, ∃ A : Finset V, IsAtom G A ∧ v ∈ A)
    {A : Finset V}, IsAtom G A →
      R.readout () ⟨V, inferInstance, inferInstance⟩ G =
        (boundaryAtoms cover A).card * A.card

private def one : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem edgelessAtom (v : Vertices.{u}) : IsAtom edgeless ({v} : Finset Vertices.{u}) := by
  refine ⟨⟨singleton_nonempty v, ?_, ?_⟩, fun B hB => ?_⟩
  · exact (by decide : ∀ w : Vertices.{u}, (opposite edgeless {w}).Nonempty) v
  · rw [edgelessConnectivity]
    exact (by decide : ∀ w : Vertices.{u}, (boundary edgeless {w}).card = 0) v
  · simpa using card_pos.mpr hB.1

private theorem edgelessCover (v : Vertices.{u}) :
    ∃ A : Finset Vertices.{u}, IsAtom edgeless A ∧ v ∈ A :=
  ⟨{v}, edgelessAtom v, mem_singleton_self v⟩

private theorem edgelessBoundaryZero : boundary edgeless ({⟨0⟩} : Finset Vertices.{u}) = ∅ := by
  decide

private theorem rejectsOne : ¬ factorArena.{u}.Law one.{u} := by
  intro h
  have hbad := @h Vertices.{u} inferInstance inferInstance edgeless.{u} inferInstance
    edgelessCover {⟨0⟩} (edgelessAtom ⟨0⟩)
  change (1 : ℕ) = (boundaryAtoms edgelessCover {⟨0⟩}).card *
    ({⟨0⟩} : Finset Vertices.{u}).card at hbad
  simp [boundaryAtoms, edgelessBoundaryZero] at hbad

noncomputable def factorEvidence :
    Registration factorArena.{u} (type_of% @vertexConnectivity_eq_boundaryAtoms_mul.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vertexConnectivity_eq_boundaryAtoms_mul.{u}, one, rejectsOne⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨one, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejectsOne⟩
    · intro e
      exact nomatch e
  dependence := depends

noncomputable def factorBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@vertexConnectivity_eq_boundaryAtoms_mul.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms.vertexConnectivity_eq_boundaryAtoms_mul.__information_unit
  realizationName := ``factorEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨factorArena.{u}⟩
  objectArena := .source ⟨factorArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source factorArena.{u} ⟨factorEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev BoundaryParameters :=
  Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
    Σ G : SimpleGraph V, DecidableRel G.Adj

private abbrev boundarySignature : Signature where
  Params := BoundaryParameters.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualBoundary : Realization boundarySignature.{u} :=
  realize boundarySignature
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A)
    (fun e => nomatch e)

private theorem boundaryDepends :
    ObservationalDependence boundarySignature.{u} actualBoundary.{u} := by
  intro _
  refine ⟨⟨Vertices.{u}, inferInstance, inferInstance, triangle.{u}, inferInstance⟩,
    ∅, {⟨0⟩}, ?_⟩
  change boundary triangle (∅ : Finset Vertices.{u}) ≠ boundary triangle {⟨0⟩}
  decide

private def fullBoundary : Realization boundarySignature.{u} :=
  realize boundarySignature (fun _ p _ => @Finset.univ p.1 p.2.1) (fun e => nomatch e)

private abbrev boundaryCountArena : Arena where
  signature := boundarySignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cover : ∀ v : V, ∃ A : Finset V, IsAtom G A ∧ v ∈ A)
    {A : Finset V}, IsAtom G A →
      (R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A).Nonempty →
        1 < (boundaryAtoms cover A).card

private theorem rejectsFullBoundary : ¬ boundaryCountArena.{u}.Law fullBoundary.{u} := by
  intro h
  have hbad := @h Vertices.{u} inferInstance inferInstance edgeless.{u} inferInstance
    edgelessCover {⟨0⟩} (edgelessAtom ⟨0⟩) (Finset.univ_nonempty)
  simp [boundaryAtoms, edgelessBoundaryZero] at hbad

noncomputable def boundaryCountEvidence :
    Registration boundaryCountArena.{u} (type_of% @one_lt_card_boundaryAtoms.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@one_lt_card_boundaryAtoms.{u}, fullBoundary, rejectsFullBoundary⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨fullBoundary, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejectsFullBoundary⟩
    · intro e
      exact nomatch e
  dependence := boundaryDepends

noncomputable def boundaryCountBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_lt_card_boundaryAtoms.{u}) (Realization boundarySignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms.one_lt_card_boundaryAtoms.__information_unit
  realizationName := ``boundaryCountEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryCountArena.{u}⟩
  objectArena := .source ⟨boundaryCountArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryCountArena.{u} ⟨boundaryCountEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize boundarySignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def emptyBoundary : Realization boundarySignature.{u} :=
  realize boundarySignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev degreeBoundArena : Arena where
  signature := boundarySignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {v : V}, v ∈ A →
      G.degree v ≤ A.card - 1 +
        (R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A).card

private theorem rejectsEmptyBoundary : ¬ degreeBoundArena.{u}.Law emptyBoundary.{u} := by
  intro h
  let v : Vertices.{u} := ⟨0⟩
  have hbad := @h Vertices.{u} inferInstance inferInstance triangle.{u} inferInstance
    {v} v (mem_singleton_self v)
  change triangle.degree v ≤ ({v} : Finset Vertices.{u}).card - 1 +
    (∅ : Finset Vertices.{u}).card at hbad
  simp [triangleDegree v] at hbad

def degreeBoundEvidence :
    Registration degreeBoundArena.{u} (type_of% @degree_le_card_sub_one_add_card_boundary.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@degree_le_card_sub_one_add_card_boundary.{u}, emptyBoundary, rejectsEmptyBoundary⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨emptyBoundary, fun j h => (h (Subsingleton.elim j i)).elim, rfl,
        rejectsEmptyBoundary⟩
    · intro e
      exact nomatch e
  dependence := boundaryDepends

def degreeBoundBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@degree_le_card_sub_one_add_card_boundary.{u}) (Realization boundarySignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.VertexConnectivity.degree_le_card_sub_one_add_card_boundary.__information_unit
  realizationName := ``degreeBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨degreeBoundArena.{u}⟩
  objectArena := .source ⟨degreeBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeBoundArena.{u} ⟨degreeBoundEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize boundarySignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
