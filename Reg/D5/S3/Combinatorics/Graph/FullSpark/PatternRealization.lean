import D5.S3.Combinatorics.Graph.FullSpark.PatternRealization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Field.Rat

/-! Source-bound observation of the rank of a candidate matrix. -/

namespace Reg.D5.S3.Combinatorics.Graph.FullSpark.PatternRealization

open LeanInformationAudit Finset
open _root_.D5.FullSpark
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u w

set_option linter.checkUnivs false in
abbrev Parameters := Σ V : Type u, Σ _ : Fintype V, Σ K : Type w, Field K

abbrev signature : Signature where
  Params := Parameters.{u, w}
  State p := Matrix p.1 p.1 p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def rankAt (p : Parameters.{u, w}) (A : signature.State p) : ℕ :=
  let _ := p.2.1
  let _ := p.2.2.2
  A.rank

def actual : Realization signature.{u, w} :=
  realize signature (fun _ p A => rankAt p A) (fun e => nomatch e)

def rejected : Realization signature.{u, w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, w}
  Law R := ∀ {V : Type u} [fV : Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type w) [fK : Field K]
    [Infinite K] (r : ℕ), 0 < r → r ≤ Fintype.card V →
    ((∃ A : Matrix V V K,
        HasGraphPattern G K A ∧ IsFullSpark K A ∧ R.readout () ⟨V, fV, K, fK⟩ A = r) ↔
      (∀ v, Fintype.card V - r ≤ G.degree v) ∧ BlockInequalities G (Fintype.card V - r))

private theorem rejected_law : ¬ arena.{u, w}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  let K := ULift.{w} ℚ
  have hr : Fintype.card V = 1 := by simp [V]
  have hn : (∀ v, Fintype.card V - 1 ≤ G.degree v) ∧ BlockInequalities G (Fintype.card V - 1) := by
    rw [hr, Nat.sub_self]
    exact ⟨fun _ => Nat.zero_le _, fun _ _ _ _ => by simp⟩
  obtain ⟨_, _, _, hf⟩ := (h G K 1 (by decide) (by omega)).mpr hn
  exact Nat.zero_ne_one hf

private theorem dependence : ObservationalDependence signature.{u, w} actual := by
  classical
  intro _
  let V := ULift.{u} Unit
  let K := ULift.{w} ℚ
  refine ⟨⟨V, inferInstance, K, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Matrix V V K).rank ≠ (1 : Matrix V V K).rank
  simp [V]

def evidence : Registration arena.{u, w} (type_of% (@exists_full_spark_iff.{u, w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_full_spark_iff.{u, w}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_full_spark_iff.{u, w}) (Realization signature.{u, w}) Unit Unit where
  unitName := `D5.FullSpark.exists_full_spark_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.FullSpark.PatternRealization.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => rankAt p A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.PatternRealization
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.FullSpark.PatternRealization
