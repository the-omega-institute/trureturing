import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
import Reg.Support.DependentFamily
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Source-bound audits for the vertex sets observed in the fragment calculus. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (
    Separates connectivity_le_cut connectivity_le_minDegree minDegree_le_connectivity
    vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

private abbrev GraphParameters :=
  Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
    Σ G : SimpleGraph V, DecidableRel G.Adj

private abbrev setSignature : Signature where
  Params := GraphParameters.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def emptySet : Realization setSignature.{u} :=
  realize setSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def fullSet : Realization setSignature.{u} :=
  realize setSignature
    (fun _ p _ => @Finset.univ p.1 p.2.1) (fun e => nomatch e)

private abbrev TwoVertices := ULift.{u} Bool

private def edgeParameters : GraphParameters.{u} :=
  ⟨TwoVertices, inferInstance, inferInstance, ⊤, inferInstance⟩

private theorem setSensitivity (arena : Arena.{u + 1, u, 0, u, 0})
    (hSignature : arena.signature = setSignature.{u})
    (actual rejected : Realization arena.signature) (h : ¬ arena.Law rejected) :
    Sensitivity arena actual := by
  constructor
  · intro i
    have hRole : Subsingleton arena.signature.Role :=
      hSignature ▸ inferInstanceAs (Subsingleton Unit)
    have hAnchor : IsEmpty arena.signature.Anchor := hSignature ▸ inferInstanceAs (IsEmpty Empty)
    exact ⟨rejected, (fun j hj => (hj (@Subsingleton.elim _ hRole j i)).elim),
      funext (fun e => (hAnchor.false e).elim), h⟩
  · intro e
    have hAnchor : IsEmpty arena.signature.Anchor := hSignature ▸ inferInstanceAs (IsEmpty Empty)
    exact (hAnchor.false e).elim

private def actualClosure : Realization setSignature.{u} :=
  realize setSignature
    (fun _ p A => @closure p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A)
    (fun e => nomatch e)

private theorem closureDepends : ObservationalDependence setSignature.{u} actualClosure := by
  rintro ⟨⟩
  refine ⟨edgeParameters, ∅, {⟨false⟩}, ?_⟩
  change closure (⊤ : SimpleGraph TwoVertices.{u}) ∅ ≠
    closure (⊤ : SimpleGraph TwoVertices.{u}) {⟨false⟩}
  decide

private def actualBoundary : Realization setSignature.{u} :=
  realize setSignature
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A)
    (fun e => nomatch e)

private theorem boundaryDepends : ObservationalDependence setSignature.{u} actualBoundary := by
  rintro ⟨⟩
  refine ⟨edgeParameters, ∅, {⟨false⟩}, ?_⟩
  change boundary (⊤ : SimpleGraph TwoVertices.{u}) ∅ ≠
    boundary (⊤ : SimpleGraph TwoVertices.{u}) {⟨false⟩}
  decide

private def actualOpposite : Realization setSignature.{u} :=
  realize setSignature
    (fun _ p A => @opposite p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A)
    (fun e => nomatch e)

private theorem oppositeDepends : ObservationalDependence setSignature.{u} actualOpposite := by
  rintro ⟨⟩
  refine ⟨edgeParameters, ∅, {⟨false⟩}, ?_⟩
  change opposite (⊤ : SimpleGraph TwoVertices.{u}) ∅ ≠
    opposite (⊤ : SimpleGraph TwoVertices.{u}) {⟨false⟩}
  decide

private abbrev closureMembershipArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {v : V},
    v ∈ R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A ↔
      v ∈ A ∨ ∃ a ∈ A, G.Adj a v

private theorem closureMembershipRejects : ¬ closureMembershipArena.{u}.Law emptySet := by
  intro h
  let v : TwoVertices.{u} := ⟨false⟩
  have hv : v ∈ (∅ : Finset TwoVertices.{u}) := by
    apply (@h TwoVertices inferInstance inferInstance ⊤ inferInstance {⟨false⟩} v).mpr
    exact Or.inl (mem_singleton_self v)
  exact Finset.notMem_empty v hv

def closureMembershipFamily :
    Registration closureMembershipArena.{u} (type_of% @mem_closure.{u}) where
  actual := actualClosure
  bridge := Iff.rfl
  variation := ⟨@mem_closure.{u}, emptySet, closureMembershipRejects⟩
  sensitivity := setSensitivity _ rfl _ _ closureMembershipRejects
  dependence := closureDepends

def closureMembershipAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_closure.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.closureMembershipUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.closureMembershipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨closureMembershipArena.{u}⟩
  objectArena := .source ⟨closureMembershipArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closureMembershipArena.{u} ⟨closureMembershipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @closure p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev boundaryMembershipArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {v : V},
    v ∈ R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A ↔
      v ∉ A ∧ ∃ a ∈ A, G.Adj a v

private theorem boundaryMembershipRejects : ¬ boundaryMembershipArena.{u}.Law emptySet := by
  intro h
  let v : TwoVertices.{u} := ⟨true⟩
  have hv : v ∈ (∅ : Finset TwoVertices.{u}) := by
    apply (@h TwoVertices inferInstance inferInstance ⊤ inferInstance {⟨false⟩} v).mpr
    decide
  exact Finset.notMem_empty v hv

def boundaryMembershipFamily :
    Registration boundaryMembershipArena.{u} (type_of% @mem_boundary.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@mem_boundary.{u}, emptySet, boundaryMembershipRejects⟩
  sensitivity := setSensitivity _ rfl _ _ boundaryMembershipRejects
  dependence := boundaryDepends

def boundaryMembershipAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_boundary.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.boundaryMembershipUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.boundaryMembershipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryMembershipArena.{u}⟩
  objectArena := .source ⟨boundaryMembershipArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryMembershipArena.{u} ⟨boundaryMembershipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev oppositeMembershipArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {v : V},
    v ∈ R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A ↔
      v ∉ closure G A

private theorem oppositeMembershipRejects : ¬ oppositeMembershipArena.{u}.Law emptySet := by
  intro h
  let v : TwoVertices.{u} := ⟨false⟩
  have hv : v ∈ (∅ : Finset TwoVertices.{u}) := by
    apply (@h TwoVertices inferInstance inferInstance ⊤ inferInstance ∅ v).mpr
    decide
  exact Finset.notMem_empty v hv

def oppositeMembershipFamily :
    Registration oppositeMembershipArena.{u} (type_of% @mem_opposite.{u}) where
  actual := actualOpposite
  bridge := Iff.rfl
  variation := ⟨@mem_opposite.{u}, emptySet, oppositeMembershipRejects⟩
  sensitivity := setSensitivity _ rfl _ _ oppositeMembershipRejects
  dependence := oppositeDepends

def oppositeMembershipAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_opposite.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.oppositeMembershipUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.oppositeMembershipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨oppositeMembershipArena.{u}⟩
  objectArena := .source ⟨oppositeMembershipArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source oppositeMembershipArena.{u} ⟨oppositeMembershipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @opposite p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev submodularArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A B : Finset V),
    (R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ (A ∩ B)).card +
      (boundary G (A ∪ B)).card ≤ (boundary G A).card + (boundary G B).card

private theorem submodularRejects : ¬ submodularArena.{u}.Law fullSet := by
  intro h
  have hbad := @h TwoVertices inferInstance inferInstance ⊤ inferInstance ∅ ∅
  change 2 + 0 ≤ 0 + 0 at hbad
  omega

def submodularFamily :
    Registration submodularArena.{u} (type_of% @boundary_submodular.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@boundary_submodular.{u}, fullSet, submodularRejects⟩
  sensitivity := setSensitivity _ rfl _ _ submodularRejects
  dependence := boundaryDepends

def submodularAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boundary_submodular.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.submodularUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.submodularFamily
  realizationSource := none
  generated := false
  arena := .source ⟨submodularArena.{u}⟩
  objectArena := .source ⟨submodularArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source submodularArena.{u} ⟨submodularFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev PathVertices := TwoVertices.{u} ⊕ Unit

private def pathParameters : GraphParameters.{u} :=
  ⟨PathVertices, inferInstance, inferInstance, completeBipartiteGraph TwoVertices Unit,
    fun x y => inferInstanceAs
      (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))⟩

private theorem pathEmptyDoesNotSeparate :
    ¬ Separates (completeBipartiteGraph TwoVertices.{u} Unit) ∅ := by
  rintro (h | h)
  · change 3 ≤ 1 at h
    omega
  · apply h
    let center : {v : PathVertices.{u} // v ∉ (∅ : Finset PathVertices.{u})} :=
      ⟨.inr (), by simp⟩
    have reachesCenter (v : {v : PathVertices.{u} // v ∉ (∅ : Finset PathVertices.{u})}) :
        (induce {v | v ∉ (∅ : Finset PathVertices.{u})}
          (completeBipartiteGraph TwoVertices.{u} Unit)).Reachable v center := by
      rcases v with ⟨v | v, hv⟩
      · exact (show (induce {v | v ∉ (∅ : Finset PathVertices.{u})}
            (completeBipartiteGraph TwoVertices.{u} Unit)).Adj ⟨.inl v, hv⟩ center from
          Or.inl ⟨rfl, rfl⟩).reachable
      · cases v
        exact Reachable.rfl
    exact fun x y => (reachesCenter x).trans (reachesCenter y).symm

private abbrev separatesArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V},
    A.Nonempty → (opposite G A).Nonempty →
      Separates G (R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ A)

private theorem separatesRejects : ¬ separatesArena.{u}.Law emptySet := by
  intro h
  let A : Finset PathVertices.{u} := {.inl ⟨false⟩}
  exact pathEmptyDoesNotSeparate (@h PathVertices inferInstance inferInstance
    (completeBipartiteGraph TwoVertices Unit) pathParameters.2.2.2.2 A
    (by decide) (by decide))

private abbrev isolated : SimpleGraph TwoVertices.{u} := ⊥

private theorem isolatedConnectivity : vertexConnectivity isolated.{u} = 0 := by
  apply Nat.eq_zero_of_le_zero
  let x : {v : TwoVertices.{u} // v ∉ (∅ : Finset TwoVertices.{u})} := ⟨⟨false⟩, by simp⟩
  let y : {v : TwoVertices.{u} // v ∉ (∅ : Finset TwoVertices.{u})} := ⟨⟨true⟩, by simp⟩
  apply connectivity_le_cut isolated (C := ∅)
  right
  intro h
  have hr := h x y
  rw [show isolated.{u} = ⊥ from rfl, induce_bot, reachable_bot] at hr
  exact (by decide : x ≠ y) hr

private theorem isolatedFragment (v : TwoVertices.{u}) :
    IsFragment isolated ({v} : Finset TwoVertices.{u}) := by
  refine ⟨singleton_nonempty v, ?_, ?_⟩
  · rcases v with ⟨v⟩
    cases v
    · decide
    · decide
  · rw [isolatedConnectivity]
    rcases v with ⟨v⟩
    cases v
    · decide
    · decide

private theorem isolatedAtom (v : TwoVertices.{u}) :
    IsAtom isolated ({v} : Finset TwoVertices.{u}) := by
  refine ⟨isolatedFragment v, fun B hB => ?_⟩
  simpa using card_pos.mpr hB.1

private abbrev oppositeFragmentArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V},
    IsFragment G A → IsFragment G (opposite G A) ∧
      R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩
        (opposite G A) = boundary G A

private theorem oppositeFragmentRejects : ¬ oppositeFragmentArena.{u}.Law fullSet := by
  intro h
  have hbad := (@h TwoVertices inferInstance inferInstance isolated inferInstance
    {⟨false⟩} (isolatedFragment ⟨false⟩)).2
  exact (by decide : (univ : Finset TwoVertices.{u}) ≠ boundary isolated {⟨false⟩}) hbad

private abbrev IntersectionParameters :=
  Σ V : Type u, Σ _ : DecidableEq V, Finset V

private abbrev intersectionSignature : Signature where
  Params := IntersectionParameters.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def intersectionReadout : Realization intersectionSignature.{u} :=
  realize intersectionSignature
    (fun _ p B => letI := p.2.1; p.2.2 ∩ B) (fun e => nomatch e)

private def unionIntervention : Realization intersectionSignature.{u} :=
  realize intersectionSignature
    (fun _ p B => letI := p.2.1; p.2.2 ∪ B) (fun e => nomatch e)

private theorem intersectionDepends :
    ObservationalDependence intersectionSignature.{u} intersectionReadout := by
  rintro ⟨⟩
  let A : Finset TwoVertices.{u} := {⟨false⟩}
  exact ⟨⟨TwoVertices, inferInstance, A⟩, ∅, A, by decide⟩

private abbrev containmentArena : Arena where
  signature := intersectionSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A F : Finset V},
    IsAtom G A → IsFragment G F →
      (R.readout () ⟨V, inferInstance, A⟩ F).Nonempty → A ⊆ F

private theorem containmentRejects : ¬ containmentArena.{u}.Law unionIntervention := by
  intro h
  have hbad := @h TwoVertices inferInstance inferInstance isolated inferInstance
    {⟨false⟩} {⟨true⟩} (isolatedAtom ⟨false⟩) (isolatedFragment ⟨true⟩) (by decide)
  exact (by decide : ¬ ({⟨false⟩} : Finset TwoVertices.{u}) ⊆ {⟨true⟩}) hbad

private abbrev atomEqualityArena : Arena where
  signature := intersectionSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V},
    IsAtom G A → IsAtom G B →
      (R.readout () ⟨V, inferInstance, A⟩ B).Nonempty → A = B

private theorem atomEqualityRejects : ¬ atomEqualityArena.{u}.Law unionIntervention := by
  intro h
  have hbad := @h TwoVertices inferInstance inferInstance isolated inferInstance
    {⟨false⟩} {⟨true⟩} (isolatedAtom ⟨false⟩) (isolatedAtom ⟨true⟩) (by decide)
  exact (by decide : ({⟨false⟩} : Finset TwoVertices.{u}) ≠ {⟨true⟩}) hbad

def separatesFamily : Registration separatesArena.{u} (type_of% @boundary_separates.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@boundary_separates.{u}, emptySet, separatesRejects⟩
  sensitivity := setSensitivity _ rfl _ _ separatesRejects
  dependence := boundaryDepends

def separatesAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boundary_separates.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.separatesUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.separatesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨separatesArena.{u}⟩
  objectArena := .source ⟨separatesArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separatesArena.{u} ⟨separatesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oppositeFragmentFamily : Registration oppositeFragmentArena.{u} (type_of% @IsFragment.opposite_fragment.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@IsFragment.opposite_fragment.{u}, fullSet, oppositeFragmentRejects⟩
  sensitivity := setSensitivity _ rfl _ _ oppositeFragmentRejects
  dependence := boundaryDepends

def oppositeFragmentAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsFragment.opposite_fragment.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.oppositeFragmentUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.oppositeFragmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨oppositeFragmentArena.{u}⟩
  objectArena := .source ⟨oppositeFragmentArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source oppositeFragmentArena.{u} ⟨oppositeFragmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def containmentFamily : Registration containmentArena.{u} (type_of% @IsAtom.subset_of_inter_nonempty.{u}) where
  actual := intersectionReadout
  bridge := Iff.rfl
  variation := ⟨@IsAtom.subset_of_inter_nonempty.{u}, unionIntervention, containmentRejects⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨unionIntervention, fun j h => (h (Subsingleton.elim j ())).elim, rfl,
        containmentRejects⟩
    · intro e
      exact nomatch e
  dependence := intersectionDepends

def containmentAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsAtom.subset_of_inter_nonempty.{u}) (Realization intersectionSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.containmentUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.containmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨containmentArena.{u}⟩
  objectArena := .source ⟨containmentArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source containmentArena.{u} ⟨containmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intersectionSignature.{u}
    (fun _ p B => letI := p.2.1; p.2.2 ∩ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def atomEqualityFamily : Registration atomEqualityArena.{u} (type_of% @IsAtom.eq_of_inter_nonempty.{u}) where
  actual := intersectionReadout
  bridge := Iff.rfl
  variation := ⟨@IsAtom.eq_of_inter_nonempty.{u}, unionIntervention, atomEqualityRejects⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨unionIntervention, fun j h => (h (Subsingleton.elim j ())).elim, rfl,
        atomEqualityRejects⟩
    · intro e
      exact nomatch e
  dependence := intersectionDepends

def atomEqualityAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsAtom.eq_of_inter_nonempty.{u}) (Realization intersectionSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomEqualityUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomEqualityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨atomEqualityArena.{u}⟩
  objectArena := .source ⟨atomEqualityArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source atomEqualityArena.{u} ⟨atomEqualityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intersectionSignature.{u}
    (fun _ p B => letI := p.2.1; p.2.2 ∩ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev GraphCarrier :=
  Σ V : Type u, Σ _ : Fintype V, DecidableEq V

private abbrev connectivitySignature : Signature where
  Params := GraphCarrier.{u}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def connectivityReadout : Realization connectivitySignature.{u} :=
  realize connectivitySignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e)

private def zeroConnectivity : Realization connectivitySignature.{u} :=
  realize connectivitySignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev atomExistenceArena : Arena where
  signature := connectivitySignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}, (∀ v, G.degree v = d) → Nonempty V →
      R.readout () ⟨V, inferInstance, inferInstance⟩ G < d → ∃ A, IsAtom G A

private theorem atomExistenceRejects : ¬ atomExistenceArena.{u}.Law zeroConnectivity := by
  intro h
  obtain ⟨A, hA⟩ := @h TwoVertices inferInstance inferInstance ⊤ inferInstance 1
    (by decide) inferInstance (by decide)
  obtain ⟨v, hv⟩ := hA.1.1
  obtain ⟨w, hw⟩ := hA.1.2.1
  apply mem_opposite.mp hw
  apply mem_closure.mpr
  by_cases hvw : v = w
  · exact Or.inl (hvw ▸ hv)
  · exact Or.inr ⟨v, hv, hvw⟩

private theorem connectivityDepends :
    ObservationalDependence connectivitySignature.{u} connectivityReadout := by
  rintro ⟨⟩
  refine ⟨⟨TwoVertices, inferInstance, inferInstance⟩, ⊤, ⊥, ?_⟩
  change vertexConnectivity (⊤ : SimpleGraph TwoVertices.{u}) ≠ vertexConnectivity isolated
  rw [isolatedConnectivity]
  have h : (⊤ : SimpleGraph TwoVertices.{u}).minDegree ≤
      vertexConnectivity (⊤ : SimpleGraph TwoVertices.{u}) :=
    minDegree_le_connectivity ⊤ (by decide)
  have hd : (⊤ : SimpleGraph TwoVertices.{u}).minDegree = 1 := by decide
  omega

private abbrev SquareVertices := TwoVertices.{u} ⊕ TwoVertices.{u}

private abbrev square : SimpleGraph SquareVertices.{u} :=
  completeBipartiteGraph TwoVertices TwoVertices

private instance squareAdj : DecidableRel (square.{u}).Adj := fun x y =>
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

private theorem squareConnectivity : vertexConnectivity square.{u} = 2 := by
  have hl : square.{u}.minDegree ≤ vertexConnectivity square.{u} :=
    minDegree_le_connectivity square (by decide)
  have hu := connectivity_le_minDegree square.{u}
  have hd : square.{u}.minDegree = 2 := by decide
  omega

private theorem squareFragment (v : SquareVertices.{u}) :
    IsFragment square ({v} : Finset SquareVertices.{u}) := by
  refine ⟨singleton_nonempty v, ?_, ?_⟩
  · exact (by decide : ∀ w : SquareVertices.{u}, (opposite square {w}).Nonempty) v
  · rw [squareConnectivity]
    exact (by decide : ∀ w : SquareVertices.{u}, (boundary square {w}).card = 2) v

private theorem squareAtom (v : SquareVertices.{u}) :
    IsAtom square ({v} : Finset SquareVertices.{u}) := by
  refine ⟨squareFragment v, fun B hB => ?_⟩
  simpa using card_pos.mpr hB.1

private abbrev boundaryContainmentArena : Arena where
  signature := setSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A F : Finset V},
    IsAtom G A → IsFragment G F → ∀ {v : V}, v ∈ A → v ∈ boundary G F →
      A ⊆ R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ F

private theorem boundaryContainmentRejects : ¬ boundaryContainmentArena.{u}.Law emptySet := by
  intro h
  let v : SquareVertices.{u} := .inl ⟨false⟩
  let w : SquareVertices.{u} := .inr ⟨false⟩
  have hv := mem_singleton_self v
  have hbad := @h SquareVertices inferInstance inferInstance square inferInstance
    {v} {w} (squareAtom v) (squareFragment w) v hv (by decide)
  exact Finset.notMem_empty v (hbad hv)

private abbrev TransportParameters := Σ V : Type u, Σ _ : SimpleGraph V, Finset V

private abbrev transportSignature : Signature where
  Params := TransportParameters.{u}
  State p := p.2.1 ≃g p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def transportReadout : Realization transportSignature.{u} :=
  realize transportSignature
    (fun _ p f => p.2.2.map f.toEquiv.toEmbedding) (fun e => nomatch e)

private def eraseTransport : Realization transportSignature.{u} :=
  realize transportSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev atomTransportArena : Arena where
  signature := transportSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V},
    IsAtom G A → ∀ f : G ≃g G, IsAtom G (R.readout () ⟨V, G, A⟩ f)

private theorem atomTransportRejects : ¬ atomTransportArena.{u}.Law eraseTransport := by
  intro h
  have hbad := @h TwoVertices inferInstance inferInstance isolated inferInstance
    {⟨false⟩} (isolatedAtom ⟨false⟩) (Iso.refl (G := isolated))
  exact Finset.not_nonempty_empty hbad.1.1

private def swapIsolated : isolated.{u} ≃g isolated.{u} where
  toEquiv := Equiv.swap ⟨false⟩ ⟨true⟩
  map_rel_iff' := by simp [isolated]

private theorem transportDepends :
    ObservationalDependence transportSignature.{u} transportReadout := by
  rintro ⟨⟩
  refine ⟨⟨TwoVertices, isolated, {⟨false⟩}⟩, Iso.refl (G := isolated), swapIsolated, ?_⟩
  decide

def boundaryContainmentFamily : Registration boundaryContainmentArena.{u} (type_of% @IsAtom.subset_boundary_of_mem.{u}) where
  actual := actualBoundary
  bridge := Iff.rfl
  variation := ⟨@IsAtom.subset_boundary_of_mem.{u}, emptySet, boundaryContainmentRejects⟩
  sensitivity := setSensitivity _ rfl _ _ boundaryContainmentRejects
  dependence := boundaryDepends

def boundaryContainmentAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsAtom.subset_boundary_of_mem.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.boundaryContainmentUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.boundaryContainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryContainmentArena.{u}⟩
  objectArena := .source ⟨boundaryContainmentArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryContainmentArena.{u} ⟨boundaryContainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature.{u}
    (fun _ p A => @boundary p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def atomExistenceFamily : Registration atomExistenceArena.{u} (type_of% @exists_atom_of_vertexConnectivity_lt_degree.{u}) where
  actual := connectivityReadout
  bridge := Iff.rfl
  variation := ⟨@exists_atom_of_vertexConnectivity_lt_degree.{u}, zeroConnectivity, atomExistenceRejects⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨zeroConnectivity, fun j h => (h (Subsingleton.elim j ())).elim, rfl,
        atomExistenceRejects⟩
    · intro e
      exact nomatch e
  dependence := connectivityDepends

noncomputable def atomExistenceAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_atom_of_vertexConnectivity_lt_degree.{u}) (Realization connectivitySignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomExistenceUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomExistenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨atomExistenceArena.{u}⟩
  objectArena := .source ⟨atomExistenceArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source atomExistenceArena.{u} ⟨atomExistenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize connectivitySignature.{u}
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def atomTransportFamily : Registration atomTransportArena.{u} (type_of% @IsAtom.map.{u}) where
  actual := transportReadout
  bridge := Iff.rfl
  variation := ⟨@IsAtom.map.{u}, eraseTransport, atomTransportRejects⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨eraseTransport, fun j h => (h (Subsingleton.elim j ())).elim, rfl,
        atomTransportRejects⟩
    · intro e
      exact nomatch e
  dependence := transportDepends

def atomTransportAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsAtom.map.{u}) (Realization transportSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomTransportUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments.atomTransportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨atomTransportArena.{u}⟩
  objectArena := .source ⟨atomTransportArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source atomTransportArena.{u} ⟨atomTransportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transportSignature.{u}
    (fun _ p f => p.2.2.map f.toEquiv.toEmbedding) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
