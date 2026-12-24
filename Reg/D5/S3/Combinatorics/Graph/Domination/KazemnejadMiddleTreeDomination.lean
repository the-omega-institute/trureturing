import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination
import Reg.Support.DependentFamily

/-! Audit the domination number on the exact tree-classification telescope. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open SimpleGraph
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination

namespace Reg.D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination

universe u
noncomputable section

private abbrev signature : Signature where
  Params := Type u
  State := SimpleGraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} (G : SimpleGraph V) [Finite V] [Nontrivial V],
    G.IsTree → (R.readout () V G = Nat.card V ↔ IsLeafCorona G)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => gammaTC G) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev Base := ULift.{u} (Fin 1)
private abbrev TwoVertices := Base.{u} ⊕ Base.{u}

private def twoVertexTree : SimpleGraph TwoVertices.{u} :=
  leafCorona (⊥ : SimpleGraph Base.{u})

private def toPath : TwoVertices.{u} ≃ Fin 2 :=
  (Equiv.ulift.sumCongr Equiv.ulift).trans finSumFinEquiv

private def pathIso : twoVertexTree.{u} ≃g pathGraph 2 where
  toEquiv := toPath
  map_rel_iff' := by
    rintro (⟨a⟩ | ⟨a⟩) (⟨b⟩ | ⟨b⟩) <;>
      fin_cases a <;> fin_cases b <;>
      simp [twoVertexTree, leafCorona, toPath, pathGraph_adj, finSumFinEquiv]

private theorem twoVertexTree_isTree : twoVertexTree.{u}.IsTree :=
  pathIso.isTree_iff.mpr (isTree_pathGraph_add_one 1)

private theorem twoVertexTree_isCorona : IsLeafCorona twoVertexTree.{u} := by
  refine ⟨Base, inferInstance, ⊥, ?_, ⟨SimpleGraph.Iso.refl (G := twoVertexTree)⟩⟩
  exact isTree_iff_minimal_connected.mpr
    ⟨Connected.of_subsingleton, fun _ _ _ => bot_le⟩

private theorem twoVertices_card : Nat.card TwoVertices.{u} = 2 := by
  rw [Nat.card_congr toPath, Nat.card_fin]

private theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  have hc := (h twoVertexTree twoVertexTree_isTree).mpr twoVertexTree_isCorona
  change 1 = Nat.card TwoVertices.{u} at hc
  rw [twoVertices_card] at hc
  omega

private theorem emptyGraph_gammaTC : gammaTC (⊥ : SimpleGraph TwoVertices.{u}) = 0 := by
  classical
  unfold gammaTC
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨D, hD, _⟩
  let v : MiddleVertex (⊥ : SimpleGraph TwoVertices.{u}) := Sum.inl (Sum.inl ⟨0⟩)
  obtain ⟨z, _, hz⟩ := hD.1 v
  cases z with
  | inl _ => exact hz
  | inr e =>
    have he := e.property
    simp at he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨TwoVertices, twoVertexTree, ⊥, ?_⟩
  change gammaTC twoVertexTree.{u} ≠ gammaTC (⊥ : SimpleGraph TwoVertices.{u})
  rw [(result twoVertexTree twoVertexTree_isTree).mpr twoVertexTree_isCorona,
    twoVertices_card, emptyGraph_gammaTC]
  decide

def source : Registration arena.{u} (arena.{u}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination.result.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => gammaTC G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{name := `autoImplicit, value := .bool false},
    {name := `relaxedAutoImplicit, value := .bool false}]

end
end Reg.D5.S3.Combinatorics.Graph.Domination.KazemnejadMiddleTreeDomination
