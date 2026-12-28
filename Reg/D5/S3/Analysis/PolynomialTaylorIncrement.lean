import D5.S3.Analysis.PolynomialTaylorIncrement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the prediction of the jet, the Taylor polynomial, its error, the derivatives and
the second difference. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.PolynomialTaylorIncrement

open _root_.D5.S3.Analysis.PolynomialTaylorIncrement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.RatioPolynomial
open Omega.RatioInterval (Mem point)
open Omega.FiniteRatio (Le Equivalent zero)
open Omega.CoeffList (hasse monomial)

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

private abbrev sigPredict : Signature :=
  signature (Σ _ : List FiniteRatio, FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualPredict : Realization sigPredict :=
  realize sigPredict (fun _ q h => predict (jet q.1 q.2) h) (fun e => nomatch e)

/-- The prediction is replaced by the value at `x`. -/
private def rejectedPredict : Realization sigPredict :=
  realize sigPredict (fun _ q _ => value q.1 q.2) (fun e => nomatch e)

private theorem dependencePredict : ObservationalDependence sigPredict actualPredict := by
  intro ⟨⟩
  exact ⟨⟨[.zero, .one], .zero⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigTaylor : Signature :=
  signature (Σ _ : Nat, Σ _ : List FiniteRatio, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualTaylor : Realization sigTaylor :=
  realize sigTaylor (fun _ q h => taylorSum q.1 q.2.1 q.2.2 h) (fun e => nomatch e)

/-- The Taylor polynomial is replaced by its constant term. -/
private def rejectedTaylor : Realization sigTaylor :=
  realize sigTaylor (fun _ q _ => value q.2.1 q.2.2) (fun e => nomatch e)

private theorem dependenceTaylor : ObservationalDependence sigTaylor actualTaylor := by
  intro ⟨⟩
  exact ⟨⟨2, [.zero, .one], .zero⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigDerivative : Signature :=
  signature (Σ _ : Nat, List FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualDerivative : Realization sigDerivative :=
  realize sigDerivative (fun _ q y => derivativeAt q.1 q.2 y) (fun e => nomatch e)

/-- Every derivative is replaced by zero. -/
private def rejectedDerivative : Realization sigDerivative :=
  realize sigDerivative (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceDerivative : ObservationalDependence sigDerivative actualDerivative := by
  intro ⟨⟩
  exact ⟨⟨0, [.zero, .one]⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigError : Signature :=
  signature (Σ _ : Nat, Σ _ : List FiniteRatio, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualError : Realization sigError :=
  realize sigError (fun _ q h => error q.1 q.2.1 q.2.2 h) (fun e => nomatch e)

/-- The error is replaced by the value at `x`. -/
private def rejectedError : Realization sigError :=
  realize sigError (fun _ q _ => value q.2.1 q.2.2) (fun e => nomatch e)

private theorem dependenceError : ObservationalDependence sigError actualError := by
  intro ⟨⟩
  exact ⟨⟨0, [.zero, .one], .zero⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigSecond : Signature :=
  signature (Σ _ : FiniteRatio, FiniteRatio) (fun _ => List FiniteRatio) (fun _ => FiniteRatio)

private def actualSecond : Realization sigSecond :=
  realize sigSecond (fun _ q p => secondDifference p q.1 q.2) (fun e => nomatch e)

/-- Every second difference is replaced by zero. -/
private def rejectedSecond : Realization sigSecond :=
  realize sigSecond (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceSecond : ObservationalDependence sigSecond actualSecond := by
  intro ⟨⟩
  exact ⟨⟨.zero, .one⟩, [], [.zero, .zero, .one], fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

namespace JetPredictionError

private abbrev arena : Arena where
  signature := sigPredict
  Law observed := ∀ (p : Omega.List FiniteRatio) (x h : FiniteRatio),
      Omega.And
        (RingJet2.Equivalent rationalRing (jet p x)
          ⟨value p x, derivativeAt 1 p x, derivativeAt 2 p x⟩)
        (Equivalent ((value p (x.add h)).sub (observed.readout () ⟨p, x⟩ h))
          ((h.mul (h.mul h)).mul (quotient 3 p x h)))

private theorem rejected_law : ¬ arena.Law rejectedPredict := fun h =>
  absurd (h [.zero, .one] .zero .one).2 (by decide)

def source : Registration arena (type_of% @jet_prediction_error) where
  actual := actualPredict
  bridge := Iff.rfl
  variation := ⟨@jet_prediction_error, rejectedPredict, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPredict rejectedPredict rejected_law
  dependence := dependencePredict

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_prediction_error) (Realization sigPredict) Unit Unit where
  unitName := .str ``jet_prediction_error "audit"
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
  readout := some (realize sigPredict (fun _ q h => predict (jet q.1 q.2) h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end JetPredictionError

namespace JetPredictionEnclosure

private abbrev arena : Arena where
  signature := sigPredict
  Law observed := ∀ (p : Omega.List FiniteRatio) (x h : FiniteRatio),
      Omega.And
        (∀ J : RatioInterval, (∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt 3 p y) J) →
          Mem ((value p (x.add h)).sub (predict (jet p x) h)) ((point (h.mul (h.mul h))).mul J))
        (∀ I : RatioInterval, Mem x I → Mem (x.add h) I →
          Mem ((value p (x.add h)).sub (observed.readout () ⟨p, x⟩ h))
            ((point (h.mul (h.mul h))).mul (horner (hasse ratios 3 p) I)))

private theorem rejected_law : ¬ arena.Law rejectedPredict := fun h =>
  absurd ((h [.zero, .one] .zero .one).2 ⟨.zero, .one⟩ (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @jet_prediction_enclosure) where
  actual := actualPredict
  bridge := Iff.rfl
  variation := ⟨@jet_prediction_enclosure, rejectedPredict, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPredict rejectedPredict rejected_law
  dependence := dependencePredict

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_prediction_enclosure) (Realization sigPredict) Unit Unit where
  unitName := .str ``jet_prediction_enclosure "audit"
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
  readout := some (realize sigPredict (fun _ q h => predict (jet q.1 q.2) h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end JetPredictionEnclosure

namespace TaylorErrorEnclosure

private abbrev arena : Arena where
  signature := sigTaylor
  Law observed := ∀ (n : Omega.Nat) (p : Omega.List FiniteRatio) (x h : FiniteRatio),
      Omega.And
        (Equivalent (value p (x.add h))
          ((observed.readout () ⟨n, p, x⟩ h).add ((ratios.pow h n).mul (quotient n p x h))))
        (Omega.And
          (∀ J : RatioInterval, (∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt n p y) J) →
            Mem (error n p x h) ((point (ratios.pow h n)).mul J))
          (∀ I : RatioInterval, Mem x I → Mem (x.add h) I →
            Omega.And
              (Mem (error n p x h) ((point (ratios.pow h n)).mul (horner (hasse ratios n p) I)))
              (Mem (error n p x h)
                ((point (ratios.pow h n)).mul (powerSum (hasse ratios n p) I)))))

private theorem rejected_law : ¬ arena.Law rejectedTaylor := fun h =>
  absurd (h 2 [.zero, .one] .zero .one).1 (by decide)

def source : Registration arena (type_of% @taylor_error_enclosure) where
  actual := actualTaylor
  bridge := Iff.rfl
  variation := ⟨@taylor_error_enclosure, rejectedTaylor, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTaylor rejectedTaylor rejected_law
  dependence := dependenceTaylor

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@taylor_error_enclosure) (Realization sigTaylor) Unit Unit where
  unitName := .str ``taylor_error_enclosure "audit"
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
  readout := some (realize sigTaylor (fun _ q h => taylorSum q.1 q.2.1 q.2.2 h) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TaylorErrorEnclosure

namespace TaylorErrorEnclosureIff

private abbrev arena : Arena where
  signature := sigDerivative
  Law observed := ∀ (n : Omega.Nat) (p : Omega.List FiniteRatio) {I : RatioInterval}
      (J : RatioInterval) (_ : Omega.Not (Equivalent I.lower I.upper)),
      Omega.Iff
        (∀ x h, Mem x I → Mem (x.add h) I → Omega.Not (Equivalent h zero) →
          Mem (error n p x h) ((point (ratios.pow h n)).mul J))
        (∀ y, Mem y I → Mem (observed.readout () ⟨n, p⟩ y) J)

private theorem rejected_law : ¬ arena.Law rejectedDerivative := fun h =>
  absurd ((h 0 [.one] (I := ⟨.zero, .one⟩) ⟨.zero, .zero⟩ (by decide)).mpr
    (fun _ _ => (by decide : Mem zero ⟨.zero, .zero⟩)) .zero .one (by decide) (by decide)
    (by decide)) (by decide)

def source : Registration arena (type_of% @taylor_error_enclosure_iff) where
  actual := actualDerivative
  bridge := Iff.rfl
  variation := ⟨@taylor_error_enclosure_iff, rejectedDerivative, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDerivative rejectedDerivative rejected_law
  dependence := dependenceDerivative

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@taylor_error_enclosure_iff) (Realization sigDerivative) Unit Unit where
  unitName := .str ``taylor_error_enclosure_iff "audit"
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
  readout := some (realize sigDerivative (fun _ q y => derivativeAt q.1 q.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TaylorErrorEnclosureIff

namespace TaylorErrorBound

private abbrev arena : Arena where
  signature := sigError
  Law observed := ∀ (n : Omega.Nat),
      Omega.And
        (∀ (p : Omega.List FiniteRatio) {x h X : FiniteRatio}, Le x.abs X → Le (x.add h).abs X →
          Le (observed.readout () ⟨n, p, x⟩ h).abs ((ratios.pow h n).abs.mul (derivativeAt n
            (absolute p) X)))
        (∀ c x h : FiniteRatio,
          Equivalent (error n (monomial ratios n c) x h) ((ratios.pow h n).mul c))

private theorem rejected_law : ¬ arena.Law rejectedError := fun h =>
  absurd ((h 1).1 [.one] (x := .zero) (h := .zero) (X := .zero) (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @taylor_error_bound) where
  actual := actualError
  bridge := Iff.rfl
  variation := ⟨@taylor_error_bound, rejectedError, rejected_law⟩
  sensitivity := sensitivity arena.Law actualError rejectedError rejected_law
  dependence := dependenceError

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@taylor_error_bound) (Realization sigError) Unit Unit where
  unitName := .str ``taylor_error_bound "audit"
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
  readout := some (realize sigError (fun _ q h => error q.1 q.2.1 q.2.2 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TaylorErrorBound

namespace SecondDifferenceError

private abbrev arena : Arena where
  signature := sigSecond
  Law observed := ∀ (x : FiniteRatio) {h : FiniteRatio} (_ : Omega.Not (Equivalent h zero)),
      Omega.And
        (∀ (p : Omega.List FiniteRatio) (J : RatioInterval),
          (∀ y, Mem y ⟨x.sub h, x.add h⟩ → Mem (derivativeAt 4 p y) J) →
          Mem (((h.mul h).inv.mul (secondDifference p x h)).sub
              ((derivativeAt 2 p x).add (derivativeAt 2 p x)))
            ((point (h.mul h)).mul (J.add J)))
        (Omega.And
          (∀ (p : Omega.List FiniteRatio) (X : FiniteRatio), Le (x.abs.add h.abs) X →
            Le (((h.mul h).inv.mul (observed.readout () ⟨x, h⟩ p)).sub
                ((derivativeAt 2 p x).add (derivativeAt 2 p x))).abs
              (((derivativeAt 4 (absolute p) X).add (derivativeAt 4 (absolute p) X)).mul (h.mul h)))
          (∀ c : FiniteRatio,
            Equivalent
              (((h.mul h).inv.mul (secondDifference (monomial ratios 4 c) x h)).sub
                ((derivativeAt 2 (monomial ratios 4 c) x).add
                  (derivativeAt 2 (monomial ratios 4 c) x)))
              ((c.add c).mul (h.mul h))))

private theorem rejected_law : ¬ arena.Law rejectedSecond := fun h =>
  absurd ((h .zero (h := .one) (by decide)).2.1 [.zero, .zero, .one] .one (by decide)) (by decide)

def source : Registration arena (type_of% @second_difference_error) where
  actual := actualSecond
  bridge := Iff.rfl
  variation := ⟨@second_difference_error, rejectedSecond, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSecond rejectedSecond rejected_law
  dependence := dependenceSecond

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@second_difference_error) (Realization sigSecond) Unit Unit where
  unitName := .str ``second_difference_error "audit"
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
  readout := some (realize sigSecond (fun _ q p => secondDifference p q.1 q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PolynomialTaylorIncrement
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SecondDifferenceError

end

end Reg.D5.S3.Analysis.PolynomialTaylorIncrement
