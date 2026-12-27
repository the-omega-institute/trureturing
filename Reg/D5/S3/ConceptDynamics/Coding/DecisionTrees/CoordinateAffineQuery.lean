import D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
open _root_.D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery

noncomputable section

universe u v

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Type v
private abbrev Classes (p : Params.{u,v}) := Set ((p.1 → p.2) → (p.1 → p.2))
set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} Classes Classes

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ C => C) (fun e => nomatch e)

private def rejected : Realization sig.{u,v} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law Q := ∀ {I : Type u} {K : Type v} [Field K]
    (C : Set ((I → K) → (I → K))) (_hC : coordinateAffineMaps ⊆ C),
    (∃ tree : PassiveProtocol (I → K) (fun _ => I → K),
      (∀ f ∈ C, (observe tree f).length ≤ 2) ∧ Set.InjOn (observe tree) C) ↔
    Q.readout () ⟨I, K⟩ C = coordinateAffineMaps

private abbrev Index := ULift.{u} Unit
private abbrev Scalar := ULift.{v} ℚ
private abbrev baseClass := coordinateAffineMaps (I := Index.{u}) (K := Scalar.{v})

private theorem bad : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro h
  have hx := (two_queries_iff baseClass (Set.Subset.rfl)).mpr rfl
  have he := (h baseClass Set.Subset.rfl).mp hx
  change ∅ = baseClass at he
  let zero : (Index.{u} → Scalar.{v}) → (Index.{u} → Scalar.{v}) := fun _ => 0
  have hm : zero ∈ baseClass := ⟨fun _ => AffineMap.const _ _ 0, rfl⟩
  rw [← he] at hm
  exact hm

def source : Registration arena.{u,v} (type_of% @two_queries_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_queries_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Index.{u}, Scalar.{v}⟩, ∅, Set.univ, ?_⟩
    change (∅ : Classes ⟨Index.{u}, Scalar.{v}⟩) ≠ Set.univ
    exact Set.empty_ne_univ

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_queries_iff.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``two_queries_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ C => C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery
