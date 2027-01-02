import D5.S3.Analysis.IntervalStreams.EffectiveNumbers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the values of a polynomial and of a machine that no machine of a list overlaps.
-/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.EffectiveNumbers

open _root_.D5.S3.Analysis.IntervalStreams.EffectiveNumbers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Computability Omega.IntervalMachine
open Omega.RatioInterval (SignChange point)
open Omega.RatioInterval.Sequence (const)
open Omega.RatioPolynomial (value)
open Omega.Arithmetic.ContinuedFraction (Convergent)

noncomputable section

universe u v

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- The class of all functions is closed under recursion. -/
private theorem every : RecursionClosed (fun _ : Nat → Nat => True) :=
  ⟨trivial, trivial, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial⟩

private theorem computed {X : Type u} {Y : Type v} (c : Coding X) (d : Coding Y) (f : X → Y) :
    Computable (fun _ => True) c d f :=
  ⟨fun n => d.code (f (c.decode n)), trivial, fun x => congrArg (fun y => d.code (f y))
    (c.decode_code x)⟩

/-- An interval whose endpoints are not in order. -/
private abbrev reversed : RatioInterval := ⟨.one, .zero⟩

/-- The machine with one state that always emits this interval. -/
private abbrev broken {S : Type u} (s : S) : Machine RatioInterval S :=
  ⟨s, fun t => (reversed, some t)⟩

private theorem broken_not_dyadic {S : Type u} (s : S) : ¬ IsDyadic (broken s) := by
  rintro ⟨I, reads, dyadic⟩
  have first : reversed = I 0 := Option.some.inj (reads 0)
  exact absurd (first ▸ dyadic.ordered 0 : RatioInterval.Ordered reversed) (by decide)

private abbrev sigValue : Signature :=
  signature (List FiniteRatio) (fun _ => RatioInterval)
    (fun _ => Machine RatioInterval RatioInterval)

private def actualValue : Realization sigValue :=
  realize sigValue (fun _ p I => polynomial p (root p I)) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedValue : Realization sigValue :=
  realize sigValue (fun _ _ I => broken I) (fun e => nomatch e)

private theorem dependenceValue : ObservationalDependence sigValue actualValue := by
  intro ⟨⟩
  exact ⟨[.zero, .one], point .zero, point .one, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval RatioInterval => M.start.lower.num) h) (by
      decide)⟩

private abbrev sigMachine : Signature :=
  signature (Unit) (fun _ => Machine RatioInterval Nat)
    (fun _ => Machine RatioInterval Nat)

private def actualMachine : Realization sigMachine :=
  realize sigMachine (fun _ _ N => N) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedMachine : Realization sigMachine :=
  realize sigMachine (fun _ _ _ => broken 0) (fun e => nomatch e)

private theorem dependenceMachine : ObservationalDependence sigMachine actualMachine := by
  intro ⟨⟩
  exact ⟨(), broken 0, broken 1, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval Nat => M.start) h) (by decide)⟩

namespace ZerosByOneProgram

private abbrev arena : Arena where
  signature := sigValue
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C),
      Omega.And
        (Computable C (Coding.ratio.list.prod (Coding.interval.prod Coding.nat))
          Coding.interval.option (fun q => (root q.fst q.snd.fst).readout q.snd.snd))
        (∀ {p : Omega.List FiniteRatio} {I : RatioInterval}, RatioInterval.Ordered I →
          Omega.And (IsEffective C (root p I))
            (SignChange (value p) I →
              Omega.And
                (∀ k J, Omega.Eq ((root p I).readout k) (Omega.Option.some J) →
                  Omega.And (RatioInterval.Inside J I) (SignChange (value p) J))
                (Omega.And (IsEffective C (observed.readout () p I))
                  (Overlap (polynomial p (root p I))
                    (Machine.ofStream (const FiniteRatio.zero))))))

private theorem rejected_law : ¬ arena.Law rejectedValue := fun h => by
  obtain ⟨_, effective, _⟩ := ((h every).2 (p := [.zero, .one])
    (I := ⟨FiniteRatio.one.neg, .one⟩) (by decide)).2 (.inl ⟨by decide, by decide⟩)
  exact broken_not_dyadic _ effective.2

def source : Registration arena (type_of% @zeros_by_one_program) where
  actual := actualValue
  bridge := Iff.rfl
  variation := ⟨@zeros_by_one_program, rejectedValue, rejected_law⟩
  sensitivity := sensitivity arena.Law actualValue rejectedValue rejected_law
  dependence := dependenceValue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeros_by_one_program) (Realization sigValue) Unit Unit where
  unitName := .str ``zeros_by_one_program "audit"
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
  readout := some (realize sigValue (fun _ p I => polynomial p (root p I)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveNumbers
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "arg", "body", "arg", "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZerosByOneProgram

namespace NumberOutsideEffectiveList

private abbrev arena : Arena where
  signature := sigMachine
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C)
      {F : Omega.Nat → Omega.Nat → RatioInterval}
      (_ : Computable C (Coding.nat.prod Coding.nat) Coding.interval (fun q => F q.fst q.snd)),
      Omega.Exists (fun N : Machine RatioInterval Omega.Nat =>
        Omega.And (IsEffective C (observed.readout () () N)) (∀ n (S : Type u) (M : Machine
          RatioInterval S),
          IsDyadic M → M.Reads (F n) → Omega.Not (Overlap N M)))

private theorem rejected_law : ¬ arena.{u}.Law rejectedMachine := fun h => by
  obtain ⟨_, effective, _⟩ := h every (F := fun _ _ => point .zero) (computed _ _ _)
  exact broken_not_dyadic _ effective.2

def source : Registration arena.{u} (type_of% @number_outside_effective_list.{u}) where
  actual := actualMachine
  bridge := Iff.rfl
  variation := ⟨@number_outside_effective_list, rejectedMachine, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualMachine rejectedMachine rejected_law
  dependence := dependenceMachine

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@number_outside_effective_list.{u}) (Realization sigMachine) Unit Unit where
  unitName := .str ``number_outside_effective_list "audit"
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
  readout := some (realize sigMachine (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveNumbers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NumberOutsideEffectiveList

namespace RecursiveNumberWithoutPrimitiveRecursiveMachine

private abbrev arena : Arena where
  signature := sigMachine
  Law observed :=
      Omega.And
        (∀ (S : Type u) (M : Machine RatioInterval S),
          IsEffective PrimitiveRecursive M → IsEffective Recursive M)
        (Omega.Exists (fun N : Machine RatioInterval Omega.Nat =>
          Omega.And (IsEffective Recursive (observed.readout () () N))
            (∀ (S : Type u) (M : Machine RatioInterval S),
              IsEffective PrimitiveRecursive M → Omega.Not (Overlap N M))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedMachine := fun h => by
  obtain ⟨_, _, effective, _⟩ := h
  exact broken_not_dyadic _ effective.2

def source : Registration arena.{u} (type_of%
  @recursive_number_without_primitive_recursive_machine.{u}) where
  actual := actualMachine
  bridge := Iff.rfl
  variation := ⟨@recursive_number_without_primitive_recursive_machine, rejectedMachine,
    rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualMachine rejectedMachine rejected_law
  dependence := dependenceMachine

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recursive_number_without_primitive_recursive_machine.{u}) (Realization sigMachine) Unit Unit
      where
  unitName := .str ``recursive_number_without_primitive_recursive_machine "audit"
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
  readout := some (realize sigMachine (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveNumbers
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

end RecursiveNumberWithoutPrimitiveRecursiveMachine

end

end Reg.D5.S3.Analysis.IntervalStreams.EffectiveNumbers
