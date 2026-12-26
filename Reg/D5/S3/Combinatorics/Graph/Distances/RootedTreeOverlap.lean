import D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of distances and of common initial edges in rooted trees. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap

universe u

private theorem dist_true_false :
    (⊤ : SimpleGraph (ULift.{u} Bool)).dist ⟨true⟩ ⟨false⟩ = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 (by simp)

/-- The complete graph on two vertices is a tree with levels `0` and `1`. -/
private theorem isTree_two : (⊤ : SimpleGraph (ULift.{u} Bool)).IsTree := by
  refine ((isLevel_iff (o := ⟨false⟩) fun b => if b.down then 1 else 0).1 ⟨?_, ?_, ?_, ?_⟩).1
  · rintro ⟨_ | _⟩ <;> simp
  · rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> simp
  · rintro ⟨_ | _⟩ h
    · simp at h
    · exact ⟨⟨false⟩, by simp, by simp⟩
  · rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> simp

private theorem commonEdges_ne :
    commonEdges (⊤ : SimpleGraph (ULift.{u} Bool)) ⟨false⟩ ⟨true⟩ ⟨false⟩ ≠
      commonEdges (⊤ : SimpleGraph (ULift.{u} Bool)) ⟨false⟩ ⟨true⟩ ⟨true⟩ := by
  have h1 := dist_add_two_mul_commonEdges isTree_two.{u} ⟨false⟩ ⟨true⟩ ⟨false⟩
  have h2 := dist_add_two_mul_commonEdges isTree_two.{u} ⟨false⟩ ⟨true⟩ ⟨true⟩
  have h3 : (⊤ : SimpleGraph (ULift.{u} Bool)).dist ⟨false⟩ ⟨true⟩ = 1 := by
    rw [SimpleGraph.dist_comm, dist_true_false]
  rw [SimpleGraph.dist_self, dist_true_false, h3] at h1
  rw [SimpleGraph.dist_self, h3] at h2
  omega

namespace IsLevelIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, SimpleGraph V) (fun p => p.1) (fun p => p.1 → ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p o => p.2.dist o) (fun e => nomatch e)

/-- Every distance is replaced by one. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} {G : SimpleGraph V} {o : V} (l : V → ℕ),
    IsLevel G o l ↔ G.IsTree ∧ l = F.readout () ⟨V, G⟩ o

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (V := PUnit.{u + 1}) (G := ⊥) (o := PUnit.unit) fun _ => 1).2
    ⟨SimpleGraph.IsTree.of_subsingleton, rfl⟩
  exact one_ne_zero ((h.root PUnit.unit).2 rfl)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, ⊤⟩, ⟨false⟩, ⟨true⟩, fun h => ?_⟩
  have h1 : (⊤ : SimpleGraph (ULift.{u} Bool)).dist ⟨false⟩ ⟨false⟩ =
    (⊤ : SimpleGraph (ULift.{u} Bool)).dist ⟨true⟩ ⟨false⟩ := congrFun h ⟨false⟩
  rw [SimpleGraph.dist_self, dist_true_false] at h1
  exact zero_ne_one h1

noncomputable def source : Registration arena.{u} (type_of% @isLevel_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLevel_iff.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isLevel_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``isLevel_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p o => p.2.dist o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IsLevelIff

namespace DistAddTwoMulCommonEdges

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : SimpleGraph V, Σ _ : V, V) (fun p => p.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => commonEdges p.2.1 p.2.2.1 p.2.2.2 a) (fun e => nomatch e)

/-- Any two root paths are declared to share exactly one edge. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} {G : SimpleGraph V} (_ : G.IsTree) (o v a : V),
    G.dist v a + 2 * F.readout () ⟨V, G, o, v⟩ a = G.dist o v + G.dist o a

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (V := PUnit.{u + 1}) (G := ⊥) SimpleGraph.IsTree.of_subsingleton PUnit.unit
    PUnit.unit PUnit.unit
  rw [SimpleGraph.dist_self] at h
  exact absurd h (by simp [rejected, realize])

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨ULift.{u} Bool, ⊤, ⟨false⟩, ⟨true⟩⟩, ⟨false⟩, ⟨true⟩, commonEdges_ne⟩

noncomputable def source : Registration arena.{u} (type_of% @dist_add_two_mul_commonEdges.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dist_add_two_mul_commonEdges.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dist_add_two_mul_commonEdges.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``dist_add_two_mul_commonEdges "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p a => commonEdges p.2.1 p.2.2.1 p.2.2.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DistAddTwoMulCommonEdges

namespace CommonEdgesCongr

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Σ _ : SimpleGraph V, Σ _ : V, V) (fun p => p.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p a => commonEdges p.2.1 p.2.2.1 p.2.2.2 a) (fun e => nomatch e)

/-- The first of the two overlaps is replaced by one. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law F := ∀ {V : Type u} {G : SimpleGraph V} {o : V} (_ : G.IsTree) {v v' a : V}
      {P : G.Walk o v} {P' : G.Walk o v'} (_ : P.IsPath) (_ : P'.IsPath)
      (_ : ∀ k ≤ G.dist o a, P.getVert k = P'.getVert k),
    F.readout () ⟨V, G, o, v⟩ a = commonEdges G o v' a

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro law
  have hT : (⊥ : SimpleGraph PUnit.{u + 1}).IsTree := SimpleGraph.IsTree.of_subsingleton
  have h : 1 = commonEdges (⊥ : SimpleGraph PUnit.{u + 1}) PUnit.unit PUnit.unit PUnit.unit :=
    law hT (P := .nil) (P' := .nil) .nil .nil fun _ _ => rfl
  have h' := dist_add_two_mul_commonEdges hT PUnit.unit PUnit.unit PUnit.unit
  rw [SimpleGraph.dist_self] at h'
  omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  exact ⟨⟨ULift.{u} Bool, ⊤, ⟨false⟩, ⟨true⟩⟩, ⟨false⟩, ⟨true⟩, commonEdges_ne⟩

noncomputable def source : Registration arena.{u} (type_of% @commonEdges_congr.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commonEdges_congr.{u}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commonEdges_congr.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``commonEdges_congr "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p a => commonEdges p.2.1 p.2.2.1 p.2.2.2 a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommonEdgesCongr

end Reg.D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
