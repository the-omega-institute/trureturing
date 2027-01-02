import D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the partial sums, of interval values, of the lower bound and of the integrals
of the exponential function, the sine and the cosine. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine

open _root_.D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral Omega.PowerSeries
open Omega.FiniteRatio (Le Lt zero one)
open Omega.RatioInterval (Inside Mem Ordered point)
open Omega.RatioInterval.Sequence (Convergent IsDyadic)

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Lt x y) :=
  inferInstanceAs (Decidable (FiniteRatio.Le x y ∧ ¬ FiniteRatio.Equivalent x y))

private instance (I J : RatioInterval) : Decidable (RatioInterval.Overlap I J) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

private instance (I J : RatioInterval) : Decidable (RatioInterval.Inside I J) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

private instance (x : FiniteRatio) (I : RatioInterval) : Decidable (RatioInterval.Mem x I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- The interval `[0, 1]`. -/
private abbrev unit : RatioInterval := ⟨.zero, .one⟩

private abbrev sigPartialSum : Signature :=
  signature (Σ _ : Nat → FiniteRatio, FiniteRatio) (fun _ => Nat)
    (fun _ => FiniteRatio)

private def actualPartialSum : Realization sigPartialSum :=
  realize sigPartialSum (fun _ q m => partialSum (divided q.1) m q.2) (fun e => nomatch e)

/-- Every partial sum is replaced by the number 1000. -/
private def rejectedPartialSum : Realization sigPartialSum :=
  realize sigPartialSum (fun _ _ _ => .ofInt 1000) (fun e => nomatch e)

private theorem dependencePartialSum : ObservationalDependence sigPartialSum actualPartialSum := by
  intro ⟨⟩
  exact ⟨⟨fun _ => .one, .one⟩, 0, 1, fun h =>
    absurd (congrArg (fun x : FiniteRatio => x.num) h) (by decide)⟩

private abbrev sigExponential : Signature :=
  signature (Σ _ : RatioInterval, RatioInterval) (fun _ => Nat)
    (fun _ => RatioInterval)

private def actualExponential : Realization sigExponential :=
  realize sigExponential (fun _ q n => ((exp q.1).map n).toFun q.2) (fun e => nomatch e)

/-- Every interval is replaced by the point 1000. -/
private def rejectedExponential : Realization sigExponential :=
  realize sigExponential (fun _ _ _ => point (.ofInt 1000)) (fun e => nomatch e)

private theorem dependenceExponential : ObservationalDependence sigExponential actualExponential :=
  by
  intro ⟨⟩
  exact ⟨⟨unit, unit⟩, 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.upper.num) h) (by decide)⟩

private abbrev sigCosine : Signature :=
  signature (Σ _ : RatioInterval, Nat) (fun _ => RatioInterval)
    (fun _ => RatioInterval)

private def actualCosine : Realization sigCosine :=
  realize sigCosine (fun _ q K => ((cos q.1).map q.2).toFun K) (fun e => nomatch e)

/-- Every interval is replaced by the point 1000. -/
private def rejectedCosine : Realization sigCosine :=
  realize sigCosine (fun _ _ _ => point (.ofInt 1000)) (fun e => nomatch e)

private theorem dependenceCosine : ObservationalDependence sigCosine actualCosine := by
  intro ⟨⟩
  exact ⟨⟨unit, 2⟩, point .zero, point .one, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigFloor : Signature :=
  signature (Unit) (fun _ => FiniteRatio)
    (fun _ => FiniteRatio)

private def actualFloor : Realization sigFloor :=
  realize sigFloor (fun _ _ x => expFloor x) (fun e => nomatch e)

/-- Every lower bound is replaced by zero. -/
private def rejectedFloor : Realization sigFloor :=
  realize sigFloor (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceFloor : ObservationalDependence sigFloor actualFloor := by
  intro ⟨⟩
  exact ⟨(), .zero, .ofInt (-2), fun h =>
    absurd (congrArg (fun x : FiniteRatio => x.denPred) h) (by decide)⟩

private abbrev sigExponentialIntegral : Signature :=
  signature (Σ _ : RatioInterval, FiniteRatio) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualExponentialIntegral : Realization sigExponentialIntegral :=
  realize sigExponentialIntegral (fun _ q b => (exp q.1).integral q.2 b) (fun e => nomatch e)

/-- Every interval is replaced by the point 1000. -/
private def rejectedExponentialIntegral : Realization sigExponentialIntegral :=
  realize sigExponentialIntegral (fun _ _ _ _ => point (.ofInt 1000)) (fun e => nomatch e)

private theorem dependenceExponentialIntegral : ObservationalDependence sigExponentialIntegral
  actualExponentialIntegral := by
  intro ⟨⟩
  exact ⟨⟨point .zero, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigCosineIntegral : Signature :=
  signature (Σ _ : RatioInterval, FiniteRatio) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualCosineIntegral : Realization sigCosineIntegral :=
  realize sigCosineIntegral (fun _ q b => (cos q.1).integral q.2 b) (fun e => nomatch e)

/-- Every interval is replaced by the point 1000. -/
private def rejectedCosineIntegral : Realization sigCosineIntegral :=
  realize sigCosineIntegral (fun _ _ _ _ => point (.ofInt 1000)) (fun e => nomatch e)

private theorem dependenceCosineIntegral : ObservationalDependence sigCosineIntegral
  actualCosineIntegral := by
  intro ⟨⟩
  exact ⟨⟨point .zero, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

namespace PartialSumsInValues

private abbrev arena : Arena where
  signature := sigPartialSum
  Law observed := ∀ {s : Omega.Nat → FiniteRatio} (bounded : Bounded s) {D I : RatioInterval}
      (_ : Ordered I) (_ : Inside I D) {x : FiniteRatio} (_ : Mem x I) {n m : Omega.Nat}
      (_ : Omega.Nat.le n m),
      Mem (observed.readout () ⟨s, x⟩ m) (((dividedExtension bounded D).map n).toFun I)

private theorem rejected_law : ¬ arena.Law rejectedPartialSum := fun h =>
  absurd (h (s := fun _ => .zero) (fun _ => (by decide : Le zero.abs one)) (D := unit) (I := point
    .zero) (by decide)
    (by decide) (x := .zero) (by decide) (n := 0) (m := 0) .refl) (by decide)

def source : Registration arena (type_of% @partial_sums_in_values) where
  actual := actualPartialSum
  bridge := Iff.rfl
  variation := ⟨@partial_sums_in_values, rejectedPartialSum, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPartialSum rejectedPartialSum rejected_law
  dependence := dependencePartialSum

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partial_sums_in_values) (Realization sigPartialSum) Unit Unit where
  unitName := .str ``partial_sums_in_values "audit"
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
  readout := some (realize sigPartialSum (fun _ q m => partialSum (divided q.1) m q.2) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PartialSumsInValues

namespace ExponentialAddition

private abbrev arena : Arena where
  signature := sigExponential
  Law observed := ∀ {D E F : RatioInterval},
      Omega.And
        (∀ {I J K : RatioInterval}, Ordered I → Ordered J → Ordered K → Inside I D → Inside J E →
          Inside K F → RatioInterval.Overlap K (I.add J) → ∀ n,
            RatioInterval.Overlap (observed.readout () ⟨F, K⟩ n)
              ((((exp D).map n).toFun I).mul (((exp E).map n).toFun J)))
        (∀ {x y : FiniteRatio}, Inside (point x) D → Inside (point y) E →
          Convergent (RatioInterval.Sequence.mul ((exp D).value x) ((exp E).value y)))

private theorem rejected_law : ¬ arena.Law rejectedExponential := fun h =>
  absurd ((@h unit unit unit).1 (I := point .zero) (J := point .zero) (K := point .zero) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0) (by decide)

def source : Registration arena (type_of% @exponential_addition) where
  actual := actualExponential
  bridge := Iff.rfl
  variation := ⟨@exponential_addition, rejectedExponential, rejected_law⟩
  sensitivity := sensitivity arena.Law actualExponential rejectedExponential rejected_law
  dependence := dependenceExponential

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponential_addition) (Realization sigExponential) Unit Unit where
  unitName := .str ``exponential_addition "audit"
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
  readout := some (realize sigExponential (fun _ q n => ((exp q.1).map n).toFun q.2) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[2, 5]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExponentialAddition

namespace TrigonometricIdentities

private abbrev arena : Arena where
  signature := sigCosine
  Law observed := ∀ {D E F : RatioInterval},
      Omega.And
        (∀ {I J : RatioInterval}, Ordered I → Ordered J → Inside I D → Inside J E → ∀ n,
          Omega.And
            (∀ {K : RatioInterval}, Ordered K → Inside K F → RatioInterval.Overlap K (I.add J) →
              Omega.And
                (RatioInterval.Overlap (observed.readout () ⟨F, n⟩ K)
                  (((((cos D).map n).toFun I).mul (((cos E).map n).toFun J)).add
                    ((((sin D).map n).toFun I).mul (((sin E).map n).toFun J)).neg))
                (RatioInterval.Overlap (((sin F).map n).toFun K)
                  (((((sin D).map n).toFun I).mul (((cos E).map n).toFun J)).add
                    ((((cos D).map n).toFun I).mul (((sin E).map n).toFun J)))))
            (RatioInterval.Overlap I J → RatioInterval.Overlap (point one)
              (((((cos D).map n).toFun I).mul (((cos D).map n).toFun I)).add
                ((((sin E).map n).toFun J).mul (((sin E).map n).toFun J)))))
        (Omega.And
          (∀ {x y : FiniteRatio}, Inside (point x) D → Inside (point y) E →
            Omega.And
              (Convergent (RatioInterval.Sequence.add
                (RatioInterval.Sequence.mul ((cos D).value x) ((cos E).value y))
                (RatioInterval.Sequence.neg
                  (RatioInterval.Sequence.mul ((sin D).value x) ((sin E).value y)))))
              (Convergent (RatioInterval.Sequence.add
                (RatioInterval.Sequence.mul ((sin D).value x) ((cos E).value y))
                (RatioInterval.Sequence.mul ((cos D).value x) ((sin E).value y)))))
          (∀ {x : FiniteRatio}, Inside (point x) D → Inside (point x) E →
            Convergent (RatioInterval.Sequence.add
              (RatioInterval.Sequence.mul ((cos D).value x) ((cos D).value x))
              (RatioInterval.Sequence.mul ((sin E).value x) ((sin E).value x)))))

private theorem rejected_law : ¬ arena.Law rejectedCosine := fun h =>
  absurd (((@h unit unit unit).1 (I := point .zero) (J := point .zero) (by decide) (by decide)
    (by decide) (by decide) 0).1 (K := point .zero) (by decide) (by decide) (by decide)).1
      (by decide)

def source : Registration arena (type_of% @trigonometric_identities) where
  actual := actualCosine
  bridge := Iff.rfl
  variation := ⟨@trigonometric_identities, rejectedCosine, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCosine rejectedCosine rejected_law
  dependence := dependenceCosine

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trigonometric_identities) (Realization sigCosine) Unit Unit where
  unitName := .str ``trigonometric_identities "audit"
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
  readout := some (realize sigCosine (fun _ q K => ((cos q.1).map q.2).toFun K) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[2, 9]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TrigonometricIdentities

namespace ExponentialPositive

private abbrev arena : Arena where
  signature := sigFloor
  Law observed := ∀ {D : RatioInterval} {x : FiniteRatio} (_ : Inside (point x) D),
      Omega.And (Lt zero (observed.readout () () x)) (∀ n, Omega.Nat.le (expLevel D x) n →
        Le (expFloor x) ((exp D).value x n).lower)

private theorem rejected_law : ¬ arena.Law rejectedFloor := fun h =>
  absurd (h (D := unit) (x := .zero) (by decide)).1 (by decide)

def source : Registration arena (type_of% @exponential_positive) where
  actual := actualFloor
  bridge := Iff.rfl
  variation := ⟨@exponential_positive, rejectedFloor, rejected_law⟩
  sensitivity := sensitivity arena.Law actualFloor rejectedFloor rejected_law
  dependence := dependenceFloor

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponential_positive) (Realization sigFloor) Unit Unit where
  unitName := .str ``exponential_positive "audit"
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
  readout := some (realize sigFloor (fun _ _ x => expFloor x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExponentialPositive

namespace ExponentialIntegral

private abbrev arena : Arena where
  signature := sigExponentialIntegral
  Law observed := ∀ {D : RatioInterval},
      Omega.And ((exp D).Primitive (exp D).value D)
        (Omega.And
          (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
            RatioInterval.Sequence.Overlap (observed.readout () ⟨D, a⟩ b) ((exp D).difference b a))
          (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
            RatioInterval.Sequence.Overlap ((exp D).integralBetween x y)
              ((exp D).differenceBetween y x)))

private theorem rejected_law : ¬ arena.Law rejectedExponentialIntegral := fun h =>
  absurd ((@h unit).2.1 (by decide : Le .zero .zero) (by decide) 0) (by decide)

def source : Registration arena (type_of% @exponential_integral) where
  actual := actualExponentialIntegral
  bridge := Iff.rfl
  variation := ⟨@exponential_integral, rejectedExponentialIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualExponentialIntegral rejectedExponentialIntegral
    rejected_law
  dependence := dependenceExponentialIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponential_integral) (Realization sigExponentialIntegral) Unit Unit where
  unitName := .str ``exponential_integral "audit"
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
  readout := some (realize sigExponentialIntegral (fun _ q b => (exp q.1).integral q.2 b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExponentialIntegral

namespace SineCosineIntegrals

private abbrev arena : Arena where
  signature := sigCosineIntegral
  Law observed := ∀ {D : RatioInterval},
      Omega.And
        (Omega.And ((cos D).Primitive (sin D).value D) ((sin D).Primitive (cos D).neg.value D))
        (Omega.And
          (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
            Omega.And
              (RatioInterval.Sequence.Overlap (observed.readout () ⟨D, a⟩ b) ((sin D).difference b
                a))
              (RatioInterval.Sequence.Overlap ((sin D).integral a b) ((cos D).difference a b)))
          (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
            Omega.And
              (RatioInterval.Sequence.Overlap ((cos D).integralBetween x y)
                ((sin D).differenceBetween y x))
              (RatioInterval.Sequence.Overlap ((sin D).integralBetween x y)
                ((cos D).differenceBetween x y))))

private theorem rejected_law : ¬ arena.Law rejectedCosineIntegral := fun h =>
  absurd (((@h unit).2.1 (by decide : Le .zero .zero) (by decide)).1 0) (by decide)

def source : Registration arena (type_of% @sine_cosine_integrals) where
  actual := actualCosineIntegral
  bridge := Iff.rfl
  variation := ⟨@sine_cosine_integrals, rejectedCosineIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCosineIntegral rejectedCosineIntegral rejected_law
  dependence := dependenceCosineIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sine_cosine_integrals) (Realization sigCosineIntegral) Unit Unit where
  unitName := .str ``sine_cosine_integrals "audit"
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
  readout := some (realize sigCosineIntegral (fun _ q b => (cos q.1).integral q.2 b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "body", "body", "body", "body", "fn", "arg", "fn",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SineCosineIntegrals

end

end Reg.D5.S3.Analysis.IntervalIntegral.ExponentialSineCosine
