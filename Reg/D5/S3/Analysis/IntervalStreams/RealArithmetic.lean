import D5.S3.Analysis.IntervalStreams.RealArithmetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Tactic.NormNum

/-! Observation of a real number in the statements on rational streams. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.RealArithmetic

open Set
open scoped Pointwise Interval
open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.Arithmetic
open _root_.D5.S3.Analysis.IntervalStreams.Inverse
open _root_.D5.S3.Analysis.IntervalStreams.CommonReal
open _root_.D5.S3.Analysis.IntervalStreams.RealArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

/-- Every real is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, zero_ne_one⟩

private theorem keeps_one : Keeps (· ≤ ·) (const (1 : ℚ)) :=
  fun _ _ => ⟨fun h => ⟨0, fun _ _ => h⟩, fun h => ⟨0, fun _ _ => h⟩⟩
private theorem lies_one {x : ℝ} : LiesIn x (const 1) ↔ x = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h := h 0
    simp only [const, Rat.cast_one] at h
    exact le_antisymm h.2 h.1
  · rintro rfl k
    simp [const]

namespace Operations

private abbrev arena : Arena where
  signature := sig
  Law R :=
      (∀ I J : Stream ℚ, Keeps (· ≤ ·) I → Ordered (· ≤ ·) I →
      Keeps (· ≤ ·) J → Ordered (· ≤ ·) J → ∀ z : ℝ,
        (LiesIn (R.readout () () z) (I * J) ↔ ∃ x y, LiesIn x I ∧ LiesIn y J ∧ x * y = z) ∧
          (LiesIn z (I + J) ↔ ∃ x y, LiesIn x I ∧ LiesIn y J ∧ x + y = z)) ∧
      ∀ (I : Stream ℚ) (z : ℝ), (LiesIn z (-I) ↔ LiesIn (-z) I) ∧
        (AvoidsZero I → (LiesIn z I⁻¹ ↔ LiesIn z⁻¹ I))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have o : Ordered (· ≤ ·) (const (1 : ℚ)) := fun _ => le_rfl
  have k := (h.1 _ _ keeps_one o keeps_one o 1).1.2
    ⟨1, 1, lies_one.2 rfl, lies_one.2 rfl, one_mul 1⟩
  obtain ⟨x, y, hx, hy, e⟩ := (lies_in_operations.1 _ _ keeps_one o keeps_one o 0).1.1 k
  rw [lies_one.1 hx, lies_one.1 hy] at e
  norm_num at e

def source : Registration arena (type_of% @lies_in_operations) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lies_in_operations, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lies_in_operations) (Realization sig) Unit Unit where
  unitName := .str ``lies_in_operations "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.RealArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Operations

namespace Reals

private abbrev arena : Arena where
  signature := sig
  Law R :=
      (∀ x : ℝ, ∃ I : Stream ℚ, Nested (· ≤ ·) I ∧ (∀ k, width I k = (1 / 2) ^ k) ∧
    Regular I ∧
      LiesIn x I) ∧
    (∀ I : Stream ℚ, Regular I → ∃! x : ℝ, LiesIn (R.readout () () x) I) ∧
    (∀ (I : Stream ℚ) (x : ℝ), Regular I → LiesIn x I →
      (Regular (-I) ∧ LiesIn (-x) (-I)) ∧
      (x ≠ 0 ↔ ∃ N, ∀ k, N ≤ k →
        (0 < I.lower k ∧ 0 < I.upper k) ∨ (I.lower k < 0 ∧ I.upper k < 0)) ∧
      (AvoidsZero I → Regular I⁻¹ ∧ LiesIn x⁻¹ I⁻¹)) ∧
    ∀ (I J : Stream ℚ) (x y : ℝ), Regular I → Regular J → LiesIn x I → LiesIn y J →
      (Overlap (· ≤ ·) I J ↔ x = y) ∧ (Regular (I + J) ∧ LiesIn (x + y) (I + J)) ∧
        (Regular (I * J) ∧ LiesIn (x * y) (I * J))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hx, _⟩ := h.2.1 (const 1) ⟨keeps_one, fun _ => le_rfl, fun ε hε => ⟨0, by
    simpa [width, const] using hε⟩⟩
  exact zero_ne_one (lies_one.1 hx)

def source : Registration arena (type_of% @regular_streams_are_reals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@regular_streams_are_reals, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@regular_streams_are_reals) (Realization sig) Unit Unit where
  unitName := .str ``regular_streams_are_reals "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.RealArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reals

end

end Reg.D5.S3.Analysis.IntervalStreams.RealArithmetic
