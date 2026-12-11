import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
import D5.S3.LinearAlgebra.Matrix.ZeroJordanChains
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.DependentFamily

/-! The source adjacency matrix as a dependent observation of the connection set. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels (MeanZero)
open _root_.D5.S3.LinearAlgebra.Matrix.ZeroJordanChains (finrank_add_matrix_rank_sq_le)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped MatrixGroups

set_option autoImplicit false
noncomputable section
universe u

private abbrev Params := Σ F : Type u, Field F

private abbrev Vertex (p : Params.{u}) :=
  letI := p.2
  PSL(2, p.1) × PSL(2, p.1)

private abbrev signature : Signature where
  Params := Params.{u}
  State p := Set (Vertex p)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix (Vertex p) (Vertex p) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, field⟩ C => @adjacencyMatrix _ (by letI := field; infer_instance) C)
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (F : Type u) [field : Field F] [Fintype F] [Fintype (GroupPairs F)],
    Fintype.card F % 4 = 3 →
    let A := r.readout () ⟨F, field⟩ (generators F)
    Fintype.card F ≤ A.rank - (A * A).rank

private abbrev FieldThree := ULift.{u} (ZMod 3)

private theorem card_fieldThree [Fintype FieldThree.{u}] :
    Fintype.card FieldThree.{u} = 3 := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ulift : FieldThree.{u} ≃ ZMod 3)).trans
    (by simp [Nat.card_eq_fintype_card])

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let F := FieldThree.{u}
  let : Fintype F := Fintype.ofFinite F
  let : Fintype (GroupPairs F) := Fintype.ofFinite _
  have hcard : Fintype.card F = 3 := card_fieldThree
  have hq : Fintype.card F % 4 = 3 := by simp only [hcard]
  have bad := h F hq
  let M : Matrix (GroupPairs F) (GroupPairs F) ℂ := 0
  have hm : M * M = M := zero_mul _
  change Fintype.card F ≤ M.rank - (M * M).rank at bad
  rw [hm, Nat.sub_self, hcard] at bad
  exact (by decide : ¬ 3 ≤ 0) bad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  intro i
  let F := ULift.{u} (ZMod 3)
  refine ⟨⟨F, inferInstance⟩, ∅, Set.univ, ?_⟩
  intro heq
  have h := congrArg
    (fun M : Matrix (PSL(2, F) × PSL(2, F)) (PSL(2, F) × PSL(2, F)) ℂ => M 1 1) heq
  change adjacencyMatrix (∅ : Set (PSL(2, F) × PSL(2, F))) 1 1 =
    adjacencyMatrix (Set.univ : Set (PSL(2, F) × PSL(2, F))) 1 1 at h
  simp [adjacencyMatrix, arc] at h

def sourceEvidence : Registration arena.{u} (type_of% @cayley_rank_gap.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cayley_rank_gap, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_rank_gap.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.sourceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, field⟩ C => @adjacencyMatrix _ (by letI := field; infer_instance) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev detectionArena : Arena where
  signature := signature.{u}
  Law r := ∀ (F : Type u) [field : Field F] [Fintype F] [Fintype (GroupPairs F)],
    Fintype.card F % 4 = 3 →
    let A : Module.End ℂ (GroupPairs F → ℂ) :=
      (r.readout () ⟨F, field⟩ (generators F)).mulVecLin
    (⨆ μ : ℂ, A.eigenspace μ) ≠ ⊤

private theorem detectionRejected : ¬ detectionArena.{u}.Law rejected := by
  intro H
  let F := FieldThree.{u}
  let : Fintype F := Fintype.ofFinite F
  let : Fintype (GroupPairs F) := Fintype.ofFinite _
  have hcard : Fintype.card F = 3 := card_fieldThree
  have hq : Fintype.card F % 4 = 3 := by simp only [hcard]
  have bad := H F hq
  let M : Matrix (GroupPairs F) (GroupPairs F) ℂ := 0
  change (⨆ μ : ℂ, Module.End.eigenspace M.mulVecLin μ) ≠ ⊤ at bad
  apply bad
  dsimp only [M]
  rw [Matrix.mulVecLin_zero]
  apply top_unique
  simpa only [Module.End.eigenspace_zero, LinearMap.ker_zero] using
    (le_iSup (fun μ : ℂ => (0 : Module.End ℂ (GroupPairs F → ℂ)).eigenspace μ) 0)

def detectionEvidence :
    Registration detectionArena.{u} (type_of% @cayley_nondiagonalizable.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cayley_nondiagonalizable, rejected, detectionRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, detectionRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def detectionRegistration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_nondiagonalizable.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.detectionUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.detectionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨detectionArena.{u}⟩
  objectArena := .source ⟨detectionArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source detectionArena.{u} ⟨detectionEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, field⟩ C => @adjacencyMatrix _ (by letI := field; infer_instance) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev chainsArena : Arena where
  signature := signature.{u}
  Law r := ∀ (F : Type u) [field : Field F] [Fintype F] [Fintype (GroupPairs F)],
    Fintype.card F % 4 = 3 → ∀ _ : ProjectivePairs F,
    let A := (r.readout () ⟨F, field⟩ (generators F)).mulVecLin
    ∃ J : MeanZero (X := Option F) ℂ →ₗ[ℂ] (GroupPairs F → ℂ),
      A.comp (A.comp J) = 0 ∧ Function.Injective (A.comp J)

private theorem chainsRejected : ¬ chainsArena.{u}.Law rejected := by
  intro H
  apply rejected_law
  intro F field fq fg hq
  let p : ProjectiveLine F := Projective.coordinateEquiv none
  let base : ProjectivePairs F := (p, p)
  obtain ⟨J, hz, hi⟩ := H F hq base
  have h := finrank_add_matrix_rank_sq_le (rejected.readout () ⟨F, field⟩ (generators F))
    J (LinearMap.congr_fun hz) hi
  rw [chain_parameter_finrank F] at h
  exact Nat.le_sub_of_add_le h

def chainsEvidence :
    Registration chainsArena.{u} (type_of% @cayley_chain_family.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cayley_chain_family, rejected, chainsRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, chainsRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def chainsRegistration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_chain_family.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.chainsUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains.chainsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chainsArena.{u}⟩
  objectArena := .source ⟨chainsArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chainsArena.{u} ⟨chainsEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, field⟩ C => @adjacencyMatrix _ (by letI := field; infer_instance) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Chains
