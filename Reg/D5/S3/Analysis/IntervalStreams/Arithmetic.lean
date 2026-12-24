import D5.S3.Analysis.IntervalStreams.Arithmetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Order.Lattice

/-! Observation of whole streams in the statements on sums, negatives and products. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.Arithmetic

open Set
open scoped Pointwise Interval
open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.Arithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev F := ULift.{u} ℚ
private instance : IsStrictOrderedRing F.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl
/-- The point 0 at level zero and the point `a` afterwards. -/
private abbrev step (a : F.{u}) : Stream F.{u} :=
  ⟨fun n => if n = 0 then 0 else a, fun n => if n = 0 then 0 else a⟩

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

namespace Congruence

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α],
      (∀ I J : Stream α, Overlap (· ≤ ·) (-I) (-J) ↔ Overlap (· ≤ ·) (R.readout () α I) J) ∧
      ∀ I I' J J' : Stream α, Overlap (· ≤ ·) I I' → Overlap (· ≤ ·) J J' →
        Overlap (· ≤ ·) (I + J) (I' + J') ∧ Overlap (· ≤ ·) (I * J) (I' * J')

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have k := (h (α := F)).1 (step 1) (step 1) |>.1
    ((overlap_congruence.1 _ _).2 fun _ => ⟨le_rfl, le_rfl⟩)
  have : (1 : F.{u}) ≤ 0 := (k 1).2
  norm_num at this

def source : Registration arena.{u} (type_of% @overlap_congruence.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@overlap_congruence, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@overlap_congruence.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``overlap_congruence "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Congruence

namespace RingLaws

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α],
      (∀ I J : Stream α, I + J = J + I ∧ I * J = J * I ∧ -I * J = -(I * J)) ∧
      (∀ I J K : Stream α, (I + J) + K = I + (J + K) ∧ (I * J) * K = I * (J * K)) ∧
      ∀ I : Stream α, const 0 + I = R.readout () α I ∧ const 0 * I = const 0 ∧
        (const 1 * I = I ↔ Ordered (· ≤ ·) I) ∧
        (Overlap (· ≤ ·) (I + -I) (const 0) ↔ Ordered (· ≤ ·) I)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have e := (ring_laws.2.2 (step.{u} 1)).1.symm.trans ((h (α := F)).2.2 (step 1)).1
  exact one_ne_zero (congrArg (fun I : Stream F.{u} => I.lower 1) e)

def source : Registration arena.{u} (type_of% @ring_laws.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_laws.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``ring_laws "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RingLaws

namespace Distributivity

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α],
      (∀ I J K : Stream α,
      (∀ k, (I * J + I * K).lower k ≤ (I * (J + K)).lower k ∧
        (I * (J + K)).upper k ≤ (I * J + I * K).upper k) ∧
      Overlap (· ≤ ·) (I * (J + K)) (I * J + I * K)) ∧
    ∀ I : Stream α, (∀ J K : Stream α, Ordered (· ≤ ·) J → Ordered (· ≤ ·) K →
      I * (J + K) = I * J + I * K) ↔ ∀ k, (R.readout () α I).lower k = I.upper k

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact zero_ne_one ((((h (α := F.{u})).2 (step 1)).1 ((distributivity.2 _).2 fun _ => rfl)) 1)

def source : Registration arena.{u} (type_of% @distributivity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distributivity, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distributivity.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``distributivity "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distributivity

namespace Structure

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α],
      (∀ I : Stream α, (Ordered (· ≤ ·) (-I) ↔ Ordered (· ≤ ·) (R.readout () α I)) ∧
      (Nested (· ≤ ·) (-I) ↔ Nested (· ≤ ·) I) ∧ (Keeps (· ≤ ·) (-I) ↔ Keeps (· ≤ ·) I) ∧
      (Nested (· ≤ ·) I → Ordered (· ≤ ·) I → Antitone (magnitude I))) ∧
    ∀ I J : Stream α, (Ordered (· ≤ ·) I → Ordered (· ≤ ·) J → Ordered (· ≤ ·) (I + J)) ∧
      (Nested (· ≤ ·) I → Nested (· ≤ ·) J → Nested (· ≤ ·) (I + J)) ∧
      (Keeps (· ≤ ·) I → Keeps (· ≤ ·) J → Keeps (· ≤ ·) (I + J)) ∧ Ordered (· ≤ ·) (I * J) ∧
      (Nested (· ≤ ·) I → Ordered (· ≤ ·) I → Nested (· ≤ ·) J → Ordered (· ≤ ·) J →
        Nested (· ≤ ·) (I * J))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Stream F.{u} := ⟨fun _ => 1, fun _ => 0⟩
  have k := (structure_preserved.1 I).1.1 (((h (α := F)).1 I).1.2 fun _ => le_rfl)
  have : (1 : F.{u}) ≤ 0 := k 0
  norm_num at this

def source : Registration arena.{u} (type_of% @structure_preserved.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@structure_preserved, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@structure_preserved.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``structure_preserved "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Structure

namespace OrderNeeded

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α]
      {x y : α} (_ : x < y),
      ∃ I : Stream α, I.lower 0 = y ∧ I.upper 0 = x ∧ Nested (· ≤ ·) I ∧ Keeps (· ≤ ·) I ∧
      ¬ Nested (· ≤ ·) (const 1 * R.readout () α I) ∧ ¬ Keeps (· ≤ ·) (const 1 * I)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, bad, _⟩ := h (zero_lt_one' F.{u})
  exact bad fun _ _ _ => ⟨le_rfl, le_rfl⟩

def source : Registration arena.{u} (type_of% @order_not_removable.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@order_not_removable, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_not_removable.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``order_not_removable "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderNeeded

namespace ProductSize

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [CommRing α] [LinearOrder α] [IsOrderedRing α]
      (I J : Stream α) (k : ℕ),
      magnitude (I * J) k = magnitude (R.readout () α I) k * magnitude J k ∧
    width (I * J) k =
      max (max (magnitude I k * |width J k|) (magnitude J k * |width I k|))
        (magnitude I k * |width J k| + magnitude J k * |width I k| -
          |width I k| * |width J k|)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have e := (magnitude_width_mul (step.{u} 1) (const 1) 1).1.symm.trans (h (step 1) (const 1) 1).1
  change max |(1 : F.{u})| |(1 : F.{u})| * max |(1 : F.{u})| |(1 : F.{u})| =
    max |(0 : F.{u})| |(0 : F.{u})| * max |(1 : F.{u})| |(1 : F.{u})| at e
  simp at e

def source : Registration arena.{u} (type_of% @magnitude_width_mul.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@magnitude_width_mul, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@magnitude_width_mul.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``magnitude_width_mul "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductSize

namespace ProductRange

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
      (I J : Stream α) (k : ℕ),
      Icc ((I * J).lower k) ((I * J).upper k) =
      [[(R.readout () α I).lower k, I.upper k]] * [[J.lower k, J.upper k]]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have e := (product_range (step.{u} 1) (const 1) 1).symm.trans (h (step 1) (const 1) 1)
  change [[(1 : F.{u}), 1]] * [[(1 : F.{u}), 1]] = [[(0 : F.{u}), 1]] * [[(1 : F.{u}), 1]] at e
  have m : (0 : F.{u}) * 1 ∈ [[(0 : F.{u}), 1]] * [[(1 : F.{u}), 1]] :=
    mul_mem_mul left_mem_uIcc left_mem_uIcc
  rw [← e] at m
  simp at m

def source : Registration arena.{u} (type_of% @product_range.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_range, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_range.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``product_range "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductRange

namespace Moduli

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
      {I J : Stream α} {μ ν : α → ℕ} (_ : Modulus μ (R.readout () α I)) (_ : Modulus ν J),
      Modulus (fun ε => max (μ (ε / 2)) (ν (ε / 2))) (I + J) ∧
      ∀ A B, (∀ k, magnitude I k ≤ A) → (∀ k, magnitude J k ≤ B) →
        Modulus (fun ε => max (μ (ε / (2 * B))) (ν (ε / (2 * A)))) (I * J)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Stream F.{u} := ⟨fun _ => 0, fun n => if n = 0 then 0 else 1⟩
  have k := (h (I := I) (J := const 0) (μ := fun _ => 0) (ν := fun _ => 0)
    (fun ε hε _ _ => by
      change |(0 : F.{u}) - 0| ≤ ε
      simpa using hε.le)
    (fun ε hε _ _ => by
      change |(0 : F.{u}) - 0| ≤ ε
      simpa using hε.le)).1 (1 / 2) (by norm_num) 1 (by simp)
  change |(1 : F.{u}) + 0 - (0 + 0)| ≤ 1 / 2 at k
  norm_num at k

def source : Registration arena.{u} (type_of% @explicit_moduli.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@explicit_moduli, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@explicit_moduli.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``explicit_moduli "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Moduli

namespace ProductBounds

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
      {I J : Stream α} (_ : Keeps (· ≤ ·) (R.readout () α I)) (_ : Ordered (· ≤ ·) I)
      (_ : Keeps (· ≤ ·) J) (_ : Ordered (· ≤ ·) J),
      Keeps (· ≤ ·) (I * J)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have constant : ∀ c : F.{u}, Keeps (· ≤ ·) (const c) := fun _ _ _ =>
    ⟨fun g => ⟨0, fun _ _ => g⟩, fun g => ⟨0, fun _ _ => g⟩⟩
  have k := h (I := step.{u} (-1)) (J := const 1) (constant 0) (fun _ => le_rfl) (constant 1)
    fun _ => le_rfl
  rw [(ring_laws.1 _ _).2.1, (ring_laws.2.2 _).2.2.1.2 fun _ => le_rfl] at k
  obtain ⟨N, hN⟩ := (k 0 (-1)).1 (by
    change ¬ (0 : F.{u}) ≤ -1
    norm_num)
  exact hN (N + 1) (Nat.le_succ N) le_rfl

def source : Registration arena.{u} (type_of% @product_keeps_bounds.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_keeps_bounds, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_keeps_bounds.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``product_keeps_bounds "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.Arithmetic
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

end ProductBounds

end

end Reg.D5.S3.Analysis.IntervalStreams.Arithmetic
