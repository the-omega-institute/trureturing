import D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Order.Basic

/-! Observation of one endpoint and of whole streams in the statements on levelwise overlap. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section
open Omega FiniteRatio

universe u

private abbrev B := ULift.{u} Bool
private abbrev leB : B.{u} → B.{u} → Prop := fun a b => a.down ≤ b.down
private theorem transB : ∀ {x y z : B.{u}}, leB x y → leB y z → leB x z := fun h g => le_trans h g
private theorem totalB (x y : B.{u}) : leB x y ∨ leB y x := le_total x.down y.down
private theorem not_true_le_false : ¬ leB.{u} ⟨true⟩ ⟨false⟩ := by
  change ¬ (true ≤ false)
  decide
/-- The point 0 at every level except level one, where it is the point 1. -/
private abbrev blip : Stream B.{u} := ⟨fun n => ⟨n == 1⟩, fun n => ⟨n == 1⟩⟩

namespace Middle

private abbrev sig : Signature :=
  signature (Σ α : Type u, Stream α) (fun p => p.1) (fun p => p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => p.2.upper 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} {le : α → α → Prop}
      (_ : ∀ {x y z}, le x y → le y z → le x z) (_ : ∀ x y, le x y ∨ le y x),
      (∀ J : Stream α, (∀ x y, Traps le J x y → le (R.readout () ⟨α, J⟩ y) x) ↔
        (∀ I K, Nested le I ∧ Ordered le I → Nested le K ∧ Ordered le K →
          Overlap le I J → Overlap le J K → Overlap le I K)) ∧
      ((∀ x y, ¬ ¬ le x y → le x y) ↔
        (∀ J : Stream α, (∀ x y, Traps le J x y → le y x) ↔
          (∀ I K, Keeps le I → Keeps le K →
            Overlap le I J → Overlap le J K → Overlap le I K)))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have right := ((transitive_middle_iff (le := leB.{u}) transB totalB).1 blip).1
    fun x y ⟨k, hk⟩ => by
      obtain ⟨low, high⟩ := hk (k + 2) (Nat.le_add_right k 2)
      exact le_trans high low
  exact not_true_le_false.{u} (((h (le := leB) transB totalB).1 blip).2 right
    ⟨false⟩ ⟨false⟩ ⟨2, fun m hm => by
      have : (m == 1) = false := by
        have two : 2 ≤ m := hm
        exact beq_false_of_ne (by omega)
      change (m == 1) ≤ false ∧ false ≤ (m == 1)
      rw [this]
      exact ⟨le_refl _, le_refl _⟩⟩)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨B, blip⟩, ⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg ULift.down h)⟩

def source : Registration arena.{u} (type_of% @transitive_middle_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transitive_middle_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transitive_middle_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``transitive_middle_iff "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Middle

namespace Outer

private abbrev sig : Signature :=
  signature (Σ α : Type u, Σ _ : α, α) (fun p => Stream p.1) (fun p => Stream p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => ⟨fun _ => p.2.2, fun _ => p.2.1⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} {le : α → α → Prop}
      (_ : ∀ {x y z}, le x y → le y z → le x z) (_ : ∀ x y, le x y ∨ le y x)
      {x y : α} (_ : ¬ le y x),
      ∃ I J K : Stream α, (Ordered le (R.readout () ⟨α, x, y⟩ I) ∧ ¬ Keeps le I) ∧
        ((Nested le J ∧ Ordered le J ∧ ∀ s t, Traps le J s t → le t s) ∧
          ((Nested le K ∧ Ordered le K) ∧ Overlap le I J ∧ Overlap le J K ∧ ¬ Overlap le I K))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, _, _, ⟨bad, _⟩, _⟩ := h (le := leB.{u}) transB totalB not_true_le_false
  exact not_true_le_false.{u} (bad 0)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨B, ⟨false⟩, ⟨true⟩⟩, ⟨fun _ => ⟨false⟩, fun _ => ⟨false⟩⟩, blip, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg (fun I : Stream B.{u} => (I.lower 1).down) h)

def source : Registration arena.{u} (type_of% @outer_hypothesis_not_removable.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_hypothesis_not_removable, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_hypothesis_not_removable.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``outer_hypothesis_not_removable "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Outer

private abbrev z : FiniteRatio := FiniteRatio.zero
private abbrev o : FiniteRatio := FiniteRatio.one
private theorem zz : FiniteRatio.Le z z := Int.NonNeg.mk 0
private theorem not_oz : ¬ FiniteRatio.Le o z := fun h => nomatch (show Int.NonNeg (-1) from h)
private abbrev Z : Stream FiniteRatio := ⟨fun _ => z, fun _ => z⟩
private abbrev N : Stream FiniteRatio := ⟨fun _ => o, fun _ => z⟩
private theorem nestedZ : Nested FiniteRatio.Le Z ∧ Ordered FiniteRatio.Le Z :=
  ⟨fun _ _ _ => ⟨zz, zz⟩, fun _ => zz⟩
private theorem overlapZ : Overlap FiniteRatio.Le Z Z := fun _ => ⟨zz, zz⟩
private theorem Z_ne_N : Z ≠ N := fun h =>
  absurd (congrArg (fun I : Stream FiniteRatio => (I.lower 0).num) h) (by decide)

namespace Laws

private abbrev sig : Signature :=
  signature Unit (fun _ => Stream FiniteRatio) (fun _ => Stream FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => N) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I : Stream FiniteRatio, Overlap FiniteRatio.Le I I ↔
        Ordered FiniteRatio.Le (R.readout () () I)) ∧
      (∀ I J : Stream FiniteRatio, Overlap FiniteRatio.Le I J → Overlap FiniteRatio.Le J I) ∧
      ∀ I J K : Stream FiniteRatio, Keeps FiniteRatio.Le I → Keeps FiniteRatio.Le K →
        (∀ e, FiniteRatio.Lt FiniteRatio.zero e → ∀ k,
          ¬ ∀ m, Nat.le k m → FiniteRatio.Le e ((J.upper m).sub (J.lower m))) →
        Overlap FiniteRatio.Le I J → Overlap FiniteRatio.Le J K → Overlap FiniteRatio.Le I K

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_oz ((h.1 Z).1 overlapZ 0)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, Z_ne_N⟩

def source : Registration arena (type_of% @rational_overlap_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_overlap_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_overlap_laws) (Realization sig) Unit Unit where
  unitName := .str ``rational_overlap_laws "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Laws

namespace Shrinking

private abbrev sig : Signature :=
  signature Unit (fun _ => Stream FiniteRatio) (fun _ => Stream FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => N) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {J : Stream FiniteRatio} (_ : Keeps FiniteRatio.Le J),
      (∀ e, FiniteRatio.Lt FiniteRatio.zero e →
        ¬ ∀ m, FiniteRatio.Le e ((J.upper m).sub (J.lower m))) ↔
      ∀ I K, Nested FiniteRatio.Le I ∧ Ordered FiniteRatio.Le I →
        Nested FiniteRatio.Le K ∧ Ordered FiniteRatio.Le K →
        Overlap FiniteRatio.Le I J → Overlap FiniteRatio.Le J K → 
          Overlap FiniteRatio.Le I (R.readout () () K)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have keeps : Keeps FiniteRatio.Le Z := fun _ _ =>
    ⟨fun h => ⟨0, fun _ _ => h⟩, fun h => ⟨0, fun _ _ => h⟩⟩
  refine not_oz ((h keeps).1 (fun e he wide => ?_) Z Z nestedZ nestedZ overlapZ overlapZ 0).2
  have low : e.num * 1 ≤ 0 * _ := wide 0
  have high : 0 * _ ≤ e.num * 1 := he.1
  refine he.2 ?_
  change (0 : Int) * _ = e.num * 1
  rw [Int.zero_mul] at *
  exact Int.le_antisymm high low

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, Z_ne_N⟩

def source : Registration arena (type_of% @rational_shrinking_iff_transitive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_shrinking_iff_transitive, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_shrinking_iff_transitive) (Realization sig) Unit Unit where
  unitName := .str ``rational_shrinking_iff_transitive "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shrinking

end

end Reg.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
