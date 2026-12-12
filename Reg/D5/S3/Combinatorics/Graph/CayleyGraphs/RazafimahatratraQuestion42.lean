import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.DependentFamily

/-! The source adjacency matrix as a dependent observation of the connection set. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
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
  realize signature (fun _ _ _ => open Classical in 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (F : Type u) [field : Field F] [Finite F], Odd (ringChar F) →
    letI := Fintype.ofFinite (PSL(2, F) × PSL(2, F))
    ∃ f : PSL(2, F) × PSL(2, F) → ℂ, f ≠ 0 ∧
      (r.readout () ⟨F, field⟩ (generators F)).mulVec f = 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let F := ULift.{u} (ZMod 3)
  have hodd : Odd (ringChar F) := by
    rw [ringChar.eq F 3]
    exact ⟨1, rfl⟩
  obtain ⟨f, hf, hz⟩ := h F hodd
  exact hf (by simpa only [rejected, realize, Matrix.one_mulVec] using hz)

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

def sourceEvidence : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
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
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42.sourceEvidence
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
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
