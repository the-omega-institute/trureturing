import D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities
import D5.S3.Combinatorics.EdgeLabeling.HaslegraveGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Observe the difference index at each fixed finite carrier. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open HaslegraveIndexCore HaslegraveTree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

noncomputable section

private abbrev Params := Σ V : Type u, Fintype V

private abbrev signature : Signature where
  Params := Params.{u}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p G => @diffIndex p.1 p.2 G) (fun e => nomatch e)

private def zero : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def sums : Realization signature.{u} :=
  realize signature (fun _ p G => @sumIndex p.1 p.2 G) (fun e => nomatch e)

private abbrev lifted {V : Type} (G : SimpleGraph V) : SimpleGraph (ULift.{u} V) :=
  G.comap ULift.down

private theorem lift_indices {V : Type} [Fintype V] (G : SimpleGraph V) :
    sumIndex (lifted.{u} G) = sumIndex G ∧ diffIndex (lifted.{u} G) = diffIndex G := by
  let e : lifted.{u} G ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
  exact ⟨le_antisymm (sumIndex_le_of_injective_hom (e := e.toHom) e.injective)
      (sumIndex_le_of_injective_hom (e := e.symm.toHom) e.symm.injective),
    le_antisymm (diffIndex_le_of_injective_hom (e := e.toHom) e.injective)
      (diffIndex_le_of_injective_hom (e := e.symm.toHom) e.symm.injective)⟩

private theorem lift_bipartite {V : Type} {G : SimpleGraph V} (h : G.IsBipartite) :
    (lifted.{u} G).IsBipartite :=
  h.of_hom (SimpleGraph.Hom.comap ULift.down G)

private theorem example_indices :
    sumIndex (lifted.{u} (graph 1 1 0)) = 2 ∧ diffIndex (lifted.{u} (graph 1 1 0)) = 1 := by
  obtain ⟨hs, hd⟩ := HaslegraveGap.exact_indices (k := 1) (r := 1) (ell := 0)
    (by decide) (by decide) (by decide)
  obtain ⟨hsl, hdl⟩ := lift_indices.{u} (graph 1 1 0)
  exact ⟨hsl.trans hs, hdl.trans hd⟩

private theorem empty_diff {V : Type u} [Fintype V] :
    diffIndex (⊥ : SimpleGraph V) = 0 := by
  obtain ⟨f, _, h⟩ := diffIndex_attained (⊥ : SimpleGraph V)
  have he : edgeDiffs (⊥ : SimpleGraph V) f = ∅ := by
    ext d
    simp [mem_edgeDiffs]
  rw [he, Finset.card_empty] at h
  exact h.symm

private theorem readout_dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} (Vertex 1 1 0), inferInstance⟩, lifted.{u} (graph 1 1 0), ⊥, ?_⟩
  change diffIndex (lifted.{u} (graph 1 1 0)) ≠ diffIndex (⊥ : SimpleGraph (ULift.{u} (Vertex 1 1 0)))
  rw [example_indices.2, empty_diff]
  exact Nat.one_ne_zero

private theorem sensitive (arena : Arena) (hSig : arena.signature = signature.{u})
    (other : Realization arena.signature) (h : ¬ arena.Law other) :
    ∀ r : Realization arena.signature, Sensitivity arena r := by
  cases arena with
  | mk σ law =>
    change σ = signature.{u} at hSig
    subst σ
    intro r
    constructor
    · intro i
      refine ⟨other, ?_, ?_, h⟩
      · intro j hij
        exact (hij (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e

namespace sumIndex_le_twice_diffIndex

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Fintype V],
    G.IsBipartite → sumIndex G ≤ 2 * R.readout () ⟨V, inferInstance⟩ G

private theorem rejected_law : ¬ arena.{u}.Law zero.{u} := by
  intro h
  have hu := h (lift_bipartite.{u} (HaslegraveTree.bipartite 1 1 0))
  change sumIndex (lifted.{u} (graph 1 1 0)) ≤ 2 * 0 at hu
  rw [example_indices.1] at hu
  omega

def family : Registration arena.{u} (type_of% (@HaslegraveIndexCore.sumIndex_le_twice_diffIndex.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@HaslegraveIndexCore.sumIndex_le_twice_diffIndex.{u}, zero, rejected_law⟩
  sensitivity := sensitive arena.{u} rfl zero rejected_law actual
  dependence := readout_dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveIndexCore.sumIndex_le_twice_diffIndex.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore.sumIndex_le_twice_diffIndex.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities.sumIndex_le_twice_diffIndex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @diffIndex p.1 p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end sumIndex_le_twice_diffIndex

namespace diffIndex_le_sumIndex_sub_one

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Fintype V],
    G.IsBipartite → 2 ≤ sumIndex G → R.readout () ⟨V, inferInstance⟩ G ≤ sumIndex G - 1

private theorem rejected_law : ¬ arena.{u}.Law sums.{u} := by
  intro h
  have hs := example_indices.{u}.1
  have hu := h (lift_bipartite.{u} (HaslegraveTree.bipartite 1 1 0)) (by omega)
  change sumIndex (lifted.{u} (graph 1 1 0)) ≤ sumIndex (lifted.{u} (graph 1 1 0)) - 1 at hu
  omega

def family : Registration arena.{u} (type_of% (@HaslegraveIndexCore.diffIndex_le_sumIndex_sub_one.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@HaslegraveIndexCore.diffIndex_le_sumIndex_sub_one.{u}, sums, rejected_law⟩
  sensitivity := sensitive arena.{u} rfl sums rejected_law actual
  dependence := readout_dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveIndexCore.diffIndex_le_sumIndex_sub_one.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore.diffIndex_le_sumIndex_sub_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities.diffIndex_le_sumIndex_sub_one.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @diffIndex p.1 p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end diffIndex_le_sumIndex_sub_one

namespace diffIndex_eq_one_of_sumIndex_eq_one

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Fintype V],
    sumIndex G = 1 → R.readout () ⟨V, inferInstance⟩ G = 1

private theorem rejected_law : ¬ arena.{u}.Law zero.{u} := by
  intro h
  have hzero : sumIndex (lifted.{u} (graph 0 1 0)) = 1 := by
    rw [(lift_indices.{u} (graph 0 1 0)).1]
    apply le_antisymm _ ((root_degree_ge (by decide : 0 < 1)).trans (degree_le_sumIndex _ root))
    calc
      sumIndex (graph 0 1 0) ≤ (edgeSums (graph 0 1 0) sumLabel).card :=
        sumIndex_le_card _ (sumLabel_injective 0 1 0)
      _ ≤ (sumSet 0 1 0).card := Finset.card_le_card fun n hn => by
        obtain ⟨a, b, ha, rfl⟩ := (mem_edgeSums _ _ _).mp hn
        exact edge_sum_mem ha
      _ = 1 := sumSet_card (by decide : 0 < 1)
  have hu := h hzero
  exact Nat.zero_ne_one hu

def family : Registration arena.{u} (type_of% (@HaslegraveIndexCore.diffIndex_eq_one_of_sumIndex_eq_one.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@HaslegraveIndexCore.diffIndex_eq_one_of_sumIndex_eq_one.{u}, zero, rejected_law⟩
  sensitivity := sensitive arena.{u} rfl zero rejected_law actual
  dependence := readout_dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveIndexCore.diffIndex_eq_one_of_sumIndex_eq_one.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore.diffIndex_eq_one_of_sumIndex_eq_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities.diffIndex_eq_one_of_sumIndex_eq_one.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @diffIndex p.1 p.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end diffIndex_eq_one_of_sumIndex_eq_one

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveBipartiteInequalities
