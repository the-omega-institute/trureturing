import D5.S3.Analysis.IntervalStreams.RationalArithmetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of whole streams of exact ratios in the statements on
sums, negatives and products. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.RationalArithmetic

open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.RationalArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio RatioInterval)
open Omega.FiniteRatio (Le Lt Equivalent zero one)

noncomputable section

private instance (x y : FiniteRatio) : Decidable (Le x y) :=
  inferInstanceAs (Decidable (_ ≤ (_ : Int)))

private abbrev sig : Signature :=
  signature Unit (fun _ => Stream FiniteRatio) (fun _ => Stream FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ I => I) (fun e => nomatch e)

/-- The stream all of whose intervals are `[0, 0]`. -/
private abbrev Z : Stream FiniteRatio := ⟨fun _ => zero, fun _ => zero⟩

/-- The stream all of whose intervals have lower endpoint `1` and upper endpoint `0`. -/
private abbrev N : Stream FiniteRatio := ⟨fun _ => one, fun _ => zero⟩

/-- Every stream is replaced by `Z`. -/
private def allZero : Realization sig :=
  realize sig (fun _ _ _ => Z) (fun e => nomatch e)

/-- Every stream is replaced by `N`. -/
private def allReversed : Realization sig :=
  realize sig (fun _ _ _ => N) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, fun h =>
    absurd (show (0 : Int) = 1 from congrArg (fun I : Stream FiniteRatio => (I.lower 0).num) h)
      (by decide)⟩

namespace OverlapCongruence

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I J : Stream FiniteRatio,
        Overlap Le (neg I) (neg J) ↔ Overlap Le (R.readout () () I) J) ∧
      ∀ I I' J J' : Stream FiniteRatio, Overlap Le I I' → Overlap Le J J' →
        Overlap Le (add I J) (add I' J') ∧ Overlap Le (mul I J) (mul I' J')

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have o : Le ((neg Z).lower 0) ((neg Z).upper 0) := by decide
  exact absurd (((h.1 Z Z).1 fun _ => ⟨o, o⟩) 0).1 (by decide)

def source : Registration arena (type_of% @overlap_congruence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@overlap_congruence, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@overlap_congruence) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OverlapCongruence

namespace RingLaws

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I J : Stream FiniteRatio, Same (add I J) (add J I) ∧
        Same (mul I J) (mul J I) ∧ Same (mul (neg I) J) (neg (mul I J))) ∧
      (∀ I J K : Stream FiniteRatio, Same (add (add I J) K) (add I (add J K)) ∧
        Same (mul (mul I J) K) (mul I (mul J K))) ∧
      ∀ I : Stream FiniteRatio, Same (add (const zero) I) (R.readout () () I) ∧
        Same (mul (const zero) I) (const zero) ∧
        (Same (mul (const one) I) I ↔ Ordered Le I) ∧
        (Overlap Le (add I (neg I)) (const zero) ↔ Ordered Le I)

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have e : (_ : Int) = _ := ((h.2.2 Z).1 0).1
  exact absurd e (by decide)

def source : Registration arena (type_of% @ring_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_laws, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_laws) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RingLaws

namespace Distributivity

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I J K : Stream FiniteRatio,
        (∀ k, RatioInterval.Inside (level (mul I (add J K)) k)
          (level (add (mul I J) (mul I K)) k)) ∧
        Overlap Le (mul I (add J K)) (add (mul I J) (mul I K))) ∧
      ∀ I : Stream FiniteRatio,
        (∀ J K : Stream FiniteRatio, Ordered Le J → Ordered Le K →
          Same (mul I (add J K)) (add (mul I J) (mul I K))) ↔
        ∀ k, Equivalent ((R.readout () () I).lower k) (I.upper k)

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have e : (_ : Int) = _ := (h.2 Z).1 ((distributivity.2 Z).2 fun _ => rfl) 0
  exact absurd e (by decide)

def source : Registration arena (type_of% @distributivity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distributivity, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distributivity) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distributivity

namespace Structure

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I : Stream FiniteRatio,
        (Ordered Le (neg I) ↔ Ordered Le (R.readout () () I)) ∧
        (Nested Le (neg I) ↔ Nested Le I) ∧ (Keeps Le (neg I) ↔ Keeps Le I) ∧
        (Nested Le I → Ordered Le I →
          ∀ k m, Nat.le k m → Le (magnitude I m) (magnitude I k))) ∧
      ∀ I J : Stream FiniteRatio, (Ordered Le I → Ordered Le J → Ordered Le (add I J)) ∧
        (Nested Le I → Nested Le J → Nested Le (add I J)) ∧
        (Keeps Le I → Keeps Le J → Keeps Le (add I J)) ∧ Ordered Le (mul I J) ∧
        (Nested Le I → Ordered Le I → Nested Le J → Ordered Le J → Nested Le (mul I J))

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have o : Le ((neg Z).lower 0) ((neg Z).upper 0) := by decide
  exact absurd ((h.1 Z).1.1 (fun _ => o) 0) (by decide)

def source : Registration arena (type_of% @structure_preserved) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@structure_preserved, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@structure_preserved) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Structure

namespace ProductBounds

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I J : Stream FiniteRatio} (_ : Keeps Le (R.readout () () I)) (_ : Ordered Le I)
      (_ : Keeps Le J) (_ : Ordered Le J), Keeps Le (mul I J)

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have constant : ∀ c : FiniteRatio, Keeps Le ⟨fun _ => c, fun _ => c⟩ := fun _ _ _ =>
    ⟨fun g => ⟨0, fun _ _ => g⟩, fun g => ⟨0, fun _ _ => g⟩⟩
  let f : Nat → FiniteRatio := fun n => Nat.rec zero (fun _ _ => one.neg) n
  have k := @h ⟨f, f⟩ ⟨fun _ => one, fun _ => one⟩ (constant zero) (fun _ => Int.le_refl _)
    (constant one) (fun _ => Int.le_refl _)
  obtain ⟨M, hM⟩ := (k 0 one.neg).1 (by decide)
  exact hM (M + 1) (Nat.le_succ M) (by
    change Le ((mul ⟨fun _ => one.neg, fun _ => one.neg⟩
      ⟨fun _ => one, fun _ => one⟩).lower 0) one.neg
    decide)

def source : Registration arena (type_of% @product_keeps_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_keeps_bounds, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_keeps_bounds) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductBounds

namespace OrderNeeded

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {x y : FiniteRatio} (_ : Lt x y),
      ∃ I : Stream FiniteRatio, I.lower Nat.zero = y ∧ I.upper Nat.zero = x ∧ Nested Le I ∧
        Keeps Le I ∧ ¬ Nested Le (mul (const one) (R.readout () () I)) ∧
        ¬ Keeps Le (mul (const one) I)

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  obtain ⟨_, _, _, _, _, bad, _⟩ := @h zero one
    ⟨show Le zero one by decide, fun e : (_ : Int) = _ => absurd e (by decide)⟩
  exact bad fun _ _ _ => ⟨Int.le_refl _, Int.le_refl _⟩

def source : Registration arena (type_of% @order_not_removable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@order_not_removable, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_not_removable) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderNeeded

namespace ProductSize

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (I J : Stream FiniteRatio) (k : Nat),
      Equivalent (magnitude (mul I J) k)
        ((magnitude (R.readout () () I) k).mul (magnitude J k)) ∧
      Equivalent (width (mul I J) k)
        (FiniteRatio.max
          (FiniteRatio.max ((magnitude I k).mul (width J k).abs)
            ((magnitude J k).mul (width I k).abs))
          ((((magnitude I k).mul (width J k).abs).add ((magnitude J k).mul (width I k).abs)).sub
            ((width I k).abs.mul (width J k).abs)))

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have e : (_ : Int) = _ := (h (const one) (const one) 0).1
  exact absurd e (by decide)

def source : Registration arena (type_of% @magnitude_width_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@magnitude_width_mul, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@magnitude_width_mul) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductSize

namespace ProductRange

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (I J : Stream FiniteRatio) (k : Nat) (z : FiniteRatio),
      (Le ((mul I J).lower k) z ∧ Le z ((mul I J).upper k)) ↔
      ∃ x, ∃ y, RatioInterval.Mem x (level (R.readout () () I) k) ∧
        RatioInterval.Mem y (level J k) ∧ Equivalent z (x.mul y)

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  obtain ⟨x, y, ⟨low, high⟩, _, e⟩ :=
    (h (const one) (const one) 0 one).1 ⟨by decide, by decide⟩
  change (0 : Int) * ((x.denPred + 1 : Nat) : Int) ≤ x.num * 1 at low
  change x.num * 1 ≤ (0 : Int) * ((x.denPred + 1 : Nat) : Int) at high
  have x0 : x.num = 0 := by omega
  change (1 : Int) * (((x.mul y).denPred + 1 : Nat) : Int) = x.num * y.num * 1 at e
  rw [x0, Int.zero_mul] at e
  omega

def source : Registration arena (type_of% @product_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_range, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_range) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductRange

namespace Moduli

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I J : Stream FiniteRatio} {μ ν : FiniteRatio → Nat}
      (_ : Modulus μ (R.readout () () I)) (_ : Modulus ν J),
      Modulus (fun ε => Nat.max (μ ε.half) (ν ε.half)) (add I J) ∧
      ∀ A B : FiniteRatio, (∀ k, Le (magnitude I k) A) → (∀ k, Le (magnitude J k) B) →
        Modulus (fun ε => Nat.max (μ (ε.mul (B.add B).inv)) (ν (ε.mul (A.add A).inv)))
          (mul I J)

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have flat : Modulus (fun _ => 0) Z := fun ε hε _ _ => hε.1
  have k := (@h ⟨fun _ => zero, fun _ => one⟩ Z (fun _ => 0) (fun _ => 0) flat flat).1
    one.half ⟨show Le zero one.half by decide,
      fun e : (_ : Int) = _ => absurd e (by decide)⟩ 0 (Nat.le_refl 0)
  exact absurd k (by decide)

def source : Registration arena (type_of% @explicit_moduli) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@explicit_moduli, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@explicit_moduli) (Realization sig) Unit Unit where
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
    owner := `D5.S3.Analysis.IntervalStreams.RationalArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Moduli

end

end Reg.D5.S3.Analysis.IntervalStreams.RationalArithmetic
