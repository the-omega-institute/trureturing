import D5.S3.Analysis.IntervalStreams.Inverse
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Order.Lattice

/-! Observation of whole streams in the statements on inverses. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.Inverse

open Set
open scoped Pointwise Interval
open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.Arithmetic
open _root_.D5.S3.Analysis.IntervalStreams.Inverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev F := ULift.{u} ℚ
private instance : IsStrictOrderedRing F.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

private abbrev sig : Signature :=
  signature (Type u) (fun α => Stream α) (fun α => Stream α)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ I => I) (fun e => nomatch e)

/-- Every endpoint is replaced by the first lower endpoint. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ I => ⟨fun _ => I.lower 0, fun _ => I.lower 0⟩) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨F, ⟨fun _ => 0, fun _ => 0⟩, ⟨fun _ => 1, fun _ => 1⟩, fun h => ?_⟩
  exact zero_ne_one (congrArg (fun I : Stream F.{u} => I.lower 0) h)

namespace InverseLaws

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α],
      (∀ I : Stream α, (Ordered (· ≤ ·) I → (Ordered (· ≤ ·) I⁻¹ ↔
        ∀ k, ((0 < I.lower k ∧ 0 < I.upper k) ∨ (I.lower k < 0 ∧ I.upper k < 0)) ∨
          (I.lower k = 0 ∧ I.upper k = 0))) ∧
      (Overlap (· ≤ ·) (I * I⁻¹) (const 1) ↔ ∀ k, ¬ (I.lower k = 0 ∧ I.upper k = 0))) ∧
    (∀ I J : Stream α, AvoidsZero I → AvoidsZero J →
      (Overlap (· ≤ ·) I⁻¹ J⁻¹ ↔ Overlap (· ≤ ·) I J)) ∧
    ∀ I : Stream α, AvoidsZero I → (Ordered (· ≤ ·) I⁻¹ ↔ Ordered (· ≤ ·) (R.readout () α I)) ∧
      (Nested (· ≤ ·) I⁻¹ ↔ Nested (· ≤ ·) I) ∧ (Keeps (· ≤ ·) I⁻¹ ↔ Keeps (· ≤ ·) I)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Stream F.{u} := ⟨fun _ => 2, fun _ => 1⟩
  have a : AvoidsZero I := fun _ => .inl ⟨zero_lt_two, zero_lt_one⟩
  have k := (inverse_laws.2.2 I a).1.1 (((h (α := F)).2.2 I a).1.2 fun _ => le_rfl)
  have : (2 : F.{u}) ≤ 1 := k 0
  norm_num at this

def source : Registration arena.{u} (type_of% @inverse_laws.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_laws.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``inverse_laws "audit"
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
  readout := some (realize sig (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.Inverse
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg",
        "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseLaws

namespace InverseModulus

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
      {I : Stream α} {μ : α → ℕ} (_ : Modulus μ (R.readout () α I)) {δ : α} {N : ℕ}
      (_ : 0 < δ) (_ : ∀ k, N ≤ k → δ ≤ |I.lower k| ∧ δ ≤ |I.upper k|),
      Modulus (fun ε => max N (μ (δ ^ 2 * ε))) I⁻¹

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Stream F.{u} := ⟨fun _ => 1, fun _ => 2⟩
  have k := h (I := I) (μ := fun _ => 0) (fun ε hε _ _ => by
      change |(1 : F.{u}) - 1| ≤ ε
      simpa using hε.le) (δ := 1) (N := 0) zero_lt_one (fun _ _ => by
      change (1 : F.{u}) ≤ |1| ∧ (1 : F.{u}) ≤ |2|
      norm_num) (1 / 4) (by norm_num) 0 (by simp)
  change |(1 : F.{u})⁻¹ - 2⁻¹| ≤ 1 / 4 at k
  rw [abs_le] at k
  norm_num at k

def source : Registration arena.{u} (type_of% @inverse_modulus.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_modulus, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_modulus.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``inverse_modulus "audit"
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
  readout := some (realize sig (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.Inverse
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseModulus

end

end Reg.D5.S3.Analysis.IntervalStreams.Inverse
