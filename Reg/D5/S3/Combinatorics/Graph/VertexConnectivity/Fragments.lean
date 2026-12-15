import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
import Reg.Support.DependentFamily

/-! Source-bound audits for the vertex sets observed in the fragment calculus. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

private structure GraphParameters where
  V : Type u
  finite : Fintype V
  decEq : DecidableEq V
  graph : SimpleGraph V
  decAdj : DecidableRel graph.Adj

private abbrev setSignature : Signature where
  Params := GraphParameters.{u}
  State p := Finset p.V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.V
  Anchor := Empty
  finiteAnchor := inferInstance

private def emptySet : Realization setSignature.{u} :=
  realize setSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def fullSet : Realization setSignature.{u} :=
  realize setSignature
    (fun _ p _ => @Finset.univ p.V p.finite) (fun e => nomatch e)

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
  realize setSignature (fun _ p A => @closure p.V p.finite p.decEq p.graph p.decAdj A)
    (fun e => nomatch e)

private theorem closureDepends : ObservationalDependence setSignature.{u} actualClosure := by
  rintro ⟨⟩
  refine ⟨edgeParameters, ∅, {⟨false⟩}, ?_⟩
  change closure (⊤ : SimpleGraph TwoVertices.{u}) ∅ ≠
    closure (⊤ : SimpleGraph TwoVertices.{u}) {⟨false⟩}
  decide

private def actualBoundary : Realization setSignature.{u} :=
  realize setSignature (fun _ p A => @boundary p.V p.finite p.decEq p.graph p.decAdj A)
    (fun e => nomatch e)

private theorem boundaryDepends : ObservationalDependence setSignature.{u} actualBoundary := by
  rintro ⟨⟩
  refine ⟨edgeParameters, ∅, {⟨false⟩}, ?_⟩
  change boundary (⊤ : SimpleGraph TwoVertices.{u}) ∅ ≠
    boundary (⊤ : SimpleGraph TwoVertices.{u}) {⟨false⟩}
  decide

private def actualOpposite : Realization setSignature.{u} :=
  realize setSignature (fun _ p A => @opposite p.V p.finite p.decEq p.graph p.decAdj A)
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
    (fun _ p A => @closure p.V p.finite p.decEq p.graph p.decAdj A) (fun e => nomatch e))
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
    (fun _ p A => @boundary p.V p.finite p.decEq p.graph p.decAdj A) (fun e => nomatch e))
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
    (fun _ p A => @opposite p.V p.finite p.decEq p.graph p.decAdj A) (fun e => nomatch e))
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
    (fun _ p A => @boundary p.V p.finite p.decEq p.graph p.decAdj A) (fun e => nomatch e))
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

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
