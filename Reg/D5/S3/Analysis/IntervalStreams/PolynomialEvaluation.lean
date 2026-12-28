import D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the values of a polynomial along an interval stream, of its derivatives and of
the interval Taylor polynomial. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.PolynomialEvaluation

open _root_.D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.RatioPolynomial
open Omega.RatioInterval (Mem Inside)
open Omega.RatioInterval.Sequence (IsDyadic Ordered Overlap sample shift)
open Omega.FiniteRatio (Equivalent zero)
open Omega.CoeffList (hasse)

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x : FiniteRatio) (I : RatioInterval) : Decidable (RatioInterval.Mem x I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

private instance (I J : RatioInterval) : Decidable (RatioInterval.Overlap I J) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

/-- The sequence with the interval `[0, 0]` at every level. -/
private abbrev Z : Nat → RatioInterval := fun _ => ⟨.zero, .zero⟩

private theorem dyadicZero : RatioInterval.Sequence.IsDyadic Z :=
  RatioInterval.Sequence.isDyadic_const .zero

private abbrev sigValues : Signature :=
  signature (List FiniteRatio) (fun _ => Nat → RatioInterval) (fun _ => Nat → RatioInterval)

private def actualValues : Realization sigValues :=
  realize sigValues (fun _ p I => evaluate p I) (fun e => nomatch e)

/-- Every polynomial is replaced by the identity. -/
private def rejectedValues : Realization sigValues :=
  realize sigValues (fun _ _ I => I) (fun e => nomatch e)

private theorem dependenceValues : ObservationalDependence sigValues actualValues := by
  intro ⟨⟩
  exact ⟨[.zero, .one], Z, (fun _ => ⟨.one, .one⟩), fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).lower.num) h) (by decide)⟩

private abbrev sigDerivative : Signature :=
  signature (Σ _ : Nat, List FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualDerivative : Realization sigDerivative :=
  realize sigDerivative (fun _ q x => derivativeAt q.1 q.2 x) (fun e => nomatch e)

/-- Every derivative is replaced by zero. -/
private def rejectedDerivative : Realization sigDerivative :=
  realize sigDerivative (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceDerivative : ObservationalDependence sigDerivative actualDerivative := by
  intro ⟨⟩
  exact ⟨⟨0, [.zero, .one]⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigSlope : Signature :=
  signature (Σ _ : List FiniteRatio, Nat → RatioInterval) (fun _ => Nat) (fun _ => RatioInterval)

private def actualSlope : Realization sigSlope :=
  realize sigSlope (fun _ q k => evaluate (hasse ratios 1 q.1)
      (sample (shift (evaluationShift (hasse ratios 1 q.1) q.2)) q.2) k) (fun e => nomatch e)

/-- Every interval value of the derivative is replaced by `[0, 0]`. -/
private def rejectedSlope : Realization sigSlope :=
  realize sigSlope (fun _ _ _ => ⟨.zero, .zero⟩) (fun e => nomatch e)

private theorem dependenceSlope : ObservationalDependence sigSlope actualSlope := by
  intro ⟨⟩
  exact ⟨⟨[.zero, .zero, .one], fun k => ⟨.ofInt k, .ofInt k⟩⟩, 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigTaylor : Signature :=
  signature (Σ _ : Nat, Σ _ : List FiniteRatio, RatioInterval)
    (fun _ => RatioInterval) (fun _ => RatioInterval)

private def actualTaylor : Realization sigTaylor :=
  realize sigTaylor (fun _ q H => intervalTaylorSum q.1 q.2.1 q.2.2 H) (fun e => nomatch e)

/-- Every interval Taylor polynomial is replaced by `[0, 0]`. -/
private def rejectedTaylor : Realization sigTaylor :=
  realize sigTaylor (fun _ _ _ => ⟨.zero, .zero⟩) (fun e => nomatch e)

private theorem dependenceTaylor : ObservationalDependence sigTaylor actualTaylor := by
  intro ⟨⟩
  exact ⟨⟨2, [.zero, .one], ⟨.zero, .zero⟩⟩, ⟨.zero, .zero⟩, ⟨.one, .one⟩, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

namespace PolynomialRespectsOverlap

private abbrev arena : Arena where
  signature := sigValues
  Law observed := ∀ (p : Omega.List FiniteRatio) {I J : Omega.Nat → RatioInterval}
      (_ : IsDyadic I) (_ : IsDyadic J) (_ : Overlap I J),
      Omega.And (IsDyadic (sample (shift (evaluationShift p I)) (evaluate p I)))
        (Omega.And (IsDyadic (sample (shift (evaluationShift p J)) (evaluate p J)))
          (Overlap (sample (shift (evaluationShift p I)) (observed.readout () p I))
            (sample (shift (evaluationShift p J)) (evaluate p J))))

private theorem rejected_law : ¬ arena.Law rejectedValues := fun h =>
  absurd ((h [.one] dyadicZero dyadicZero fun _ => (by decide : RatioInterval.Overlap
    ⟨.zero, .zero⟩ ⟨.zero, .zero⟩)).2.2 0) (by decide)

def source : Registration arena (type_of% @polynomial_respects_overlap) where
  actual := actualValues
  bridge := Iff.rfl
  variation := ⟨@polynomial_respects_overlap, rejectedValues, rejected_law⟩
  sensitivity := sensitivity arena.Law actualValues rejectedValues rejected_law
  dependence := dependenceValues

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polynomial_respects_overlap) (Realization sigValues) Unit Unit where
  unitName := .str ``polynomial_respects_overlap "audit"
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
  readout := some (realize sigValues (fun _ p I => evaluate p I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PolynomialRespectsOverlap

namespace DerivativeStreams

private abbrev arena : Arena where
  signature := sigDerivative
  Law observed := ∀ (n : Omega.Nat) (p : Omega.List FiniteRatio) {I : Omega.Nat → RatioInterval}
      (_ : IsDyadic I),
      Omega.And
        (IsDyadic (evaluate (hasse ratios n p)
          (sample (shift (evaluationShift (hasse ratios n p) I)) I)))
        (∀ (k : Omega.Nat) (x : FiniteRatio),
          Mem x (sample (shift (evaluationShift (hasse ratios n p) I)) I k) →
            Omega.And
              (Mem (observed.readout () ⟨n, p⟩ x) (evaluate (hasse ratios n p)
                (sample (shift (evaluationShift (hasse ratios n p) I)) I) k))
              (∀ h, Mem (x.add h) (sample (shift (evaluationShift (hasse ratios n p) I)) I k) →
                Mem (quotient n p x h) (evaluate (hasse ratios n p)
                  (sample (shift (evaluationShift (hasse ratios n p) I)) I) k)))

private theorem rejected_law : ¬ arena.Law rejectedDerivative := fun h =>
  absurd ((h 0 [.one] dyadicZero).2 0 .zero (by decide)).1 (by decide)

def source : Registration arena (type_of% @derivative_streams) where
  actual := actualDerivative
  bridge := Iff.rfl
  variation := ⟨@derivative_streams, rejectedDerivative, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDerivative rejectedDerivative rejected_law
  dependence := dependenceDerivative

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derivative_streams) (Realization sigDerivative) Unit Unit where
  unitName := .str ``derivative_streams "audit"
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
  readout := some (realize sigDerivative (fun _ q x => derivativeAt q.1 q.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body", "fn", "arg", "fn",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DerivativeStreams

namespace DifferenceQuotientInDerivativeStream

private abbrev arena : Arena where
  signature := sigSlope
  Law observed := ∀ (p : Omega.List FiniteRatio) (I : Omega.Nat → RatioInterval) (k : Omega.Nat)
      {x h : FiniteRatio} (_ : Mem x (sample (shift (evaluationShift (hasse ratios 1 p) I)) I k))
      (_ : Mem (x.add h) (sample (shift (evaluationShift (hasse ratios 1 p) I)) I k))
      (_ : Omega.Not (Equivalent h zero)),
      Mem (h.inv.mul ((value p (x.add h)).sub (value p x)))
        (observed.readout () ⟨p, I⟩ k)

private theorem rejected_law : ¬ arena.Law rejectedSlope := fun h =>
  absurd (h [.zero, .one] (fun _ => ⟨.zero, .one⟩) 0 (x := .zero) (h := .one) (by decide)
    (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @difference_quotient_in_derivative_stream) where
  actual := actualSlope
  bridge := Iff.rfl
  variation := ⟨@difference_quotient_in_derivative_stream, rejectedSlope, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSlope rejectedSlope rejected_law
  dependence := dependenceSlope

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@difference_quotient_in_derivative_stream) (Realization sigSlope) Unit Unit where
  unitName := .str ``difference_quotient_in_derivative_stream "audit"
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
  readout := some (realize sigSlope (fun _ q k => evaluate (hasse ratios 1 q.1)
      (sample (shift (evaluationShift (hasse ratios 1 q.1) q.2)) q.2) k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DifferenceQuotientInDerivativeStream

namespace TaylorFormulaAlongStreams

private abbrev arena : Arena where
  signature := sigTaylor
  Law observed := ∀ (n : Omega.Nat) (p : Omega.List FiniteRatio),
      Omega.And
        (∀ {I H L : RatioInterval} {x h : FiniteRatio}, Mem x I → Mem h H → Mem x L →
          Mem (x.add h) L →
          Mem (value p (x.add h)) ((observed.readout () ⟨n, p, I⟩ H).add
            ((intervalPow H n).mul (horner (hasse ratios n p) L))))
        (∀ {I H L : Omega.Nat → RatioInterval}, Ordered I → Ordered H →
          (∀ k, Inside (I k) (L k)) → (∀ k, Inside ((I k).add (H k)) (L k)) →
          Overlap (evaluate p (RatioInterval.Sequence.add I H))
            (fun k => (intervalTaylorSum n p (I k) (H k)).add
              ((intervalPow (H k) n).mul (horner (hasse ratios n p) (L k)))))

private theorem rejected_law : ¬ arena.Law rejectedTaylor := fun h =>
  absurd ((h 1 [.one]).1 (I := ⟨.zero, .zero⟩) (H := ⟨.zero, .zero⟩) (L := ⟨.zero, .zero⟩)
    (x := .zero) (h := .zero) (by decide) (by decide) (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @taylor_formula_along_streams) where
  actual := actualTaylor
  bridge := Iff.rfl
  variation := ⟨@taylor_formula_along_streams, rejectedTaylor, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTaylor rejectedTaylor rejected_law
  dependence := dependenceTaylor

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@taylor_formula_along_streams) (Realization sigTaylor) Unit Unit where
  unitName := .str ``taylor_formula_along_streams "audit"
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
  readout := some (realize sigTaylor (fun _ q H => intervalTaylorSum q.1 q.2.1 q.2.2 H) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TaylorFormulaAlongStreams

end

end Reg.D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
