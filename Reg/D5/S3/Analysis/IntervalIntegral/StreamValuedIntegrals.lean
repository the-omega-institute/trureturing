import D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the value of a stream extension at a point and at a stream and of its integral.
-/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals

open _root_.D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt zero)
open Omega.RatioInterval (Inside point)
open Omega.RatioInterval.Sequence (IsDyadic Modulus Nested const isDyadic_const sample shift)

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

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- An interval whose endpoints are not in order. -/
private abbrev reversed : RatioInterval := ⟨.one, .zero⟩

/-- The interval `[0, 1]`. -/
private abbrev unit : RatioInterval := ⟨.zero, .one⟩

/-- The interval extension of the zero function on `[0, 1]`. -/
private abbrev nil : Extension unit where
  map := ⟨fun _ => ⟨.zero, .zero⟩, fun _ _ _ => by decide, fun _ _ _ _ _ => by decide⟩
  precision ε := ε
  precision_pos _ h := h
  narrow _ _ h _ _ _ := h.1

/-- The interval extension of the identity on `[0, 1]`. -/
private abbrev same : Extension unit where
  map := ⟨fun I => I, fun _ o _ => o, fun _ _ _ h _ => h⟩
  precision ε := ε
  precision_pos _ h := h
  narrow _ _ _ _ _ h := h

private abbrev sigEval : Signature :=
  signature (Σ D : RatioInterval, StreamExtension D) (fun _ => Nat → RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualEval : Realization sigEval :=
  realize sigEval (fun _ q x => q.2.eval x) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedEval : Realization sigEval :=
  realize sigEval (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceEval : ObservationalDependence sigEval actualEval := by
  intro ⟨⟩
  exact ⟨⟨unit, .ofExtension same⟩, const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigIntegral : Signature :=
  signature (Σ D : RatioInterval, Σ _ : StreamExtension D, FiniteRatio) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualIntegral : Realization sigIntegral :=
  realize sigIntegral (fun _ q b => q.2.1.integral q.2.2 b) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedIntegral : Realization sigIntegral :=
  realize sigIntegral (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceIntegral : ObservationalDependence sigIntegral actualIntegral := by
  intro ⟨⟩
  exact ⟨⟨unit, .ofExtension same, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigValue : Signature :=
  signature (Σ D : RatioInterval, StreamExtension D) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualValue : Realization sigValue :=
  realize sigValue (fun _ q x => q.2.value x) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedValue : Realization sigValue :=
  realize sigValue (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceValue : ObservationalDependence sigValue actualValue := by
  intro ⟨⟩
  exact ⟨⟨unit, .ofExtension same⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigRational : Signature :=
  signature (Σ D : RatioInterval, Σ _ : Extension D, FiniteRatio) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualRational : Realization sigRational :=
  realize sigRational (fun _ q b => (StreamExtension.ofExtension q.2.1).integral q.2.2 b) (fun e =>
    nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedRational : Realization sigRational :=
  realize sigRational (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceRational : ObservationalDependence sigRational actualRational := by
  intro ⟨⟩
  exact ⟨⟨unit, same, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

namespace ValuesAtStreams

private abbrev arena : Arena where
  signature := sigEval
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D),
      Omega.And
        (∀ {x : Omega.Nat → RatioInterval}, IsDyadic x → (∀ n, Inside (x n) D) →
          IsDyadic (observed.readout () ⟨D, F⟩ x))
        (∀ (G : StreamExtension D) {x y : Omega.Nat → RatioInterval},
          (∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p)) →
          RatioInterval.Sequence.Ordered x → RatioInterval.Sequence.Ordered y →
          (∀ n, Inside (x n) D) → (∀ n, Inside (y n) D) → RatioInterval.Sequence.Overlap x y →
            RatioInterval.Sequence.Overlap (F.along x) (G.along y))

private theorem rejected_law : ¬ arena.Law rejectedEval := fun h =>
  absurd (((h (.ofExtension nil)).1 (x := const .zero) (isDyadic_const _)
    (fun _ => (by decide : Inside (point .zero) unit))).ordered 0) (by decide)

def source : Registration arena (type_of% @values_at_streams) where
  actual := actualEval
  bridge := Iff.rfl
  variation := ⟨@values_at_streams, rejectedEval, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEval rejectedEval rejected_law
  dependence := dependenceEval

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@values_at_streams) (Realization sigEval) Unit Unit where
  unitName := .str ``values_at_streams "audit"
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
  readout := some (realize sigEval (fun _ q x => q.2.eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ValuesAtStreams

namespace IntegralIsIntervalStream

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D) {a b : FiniteRatio} (_ : Le a b)
      (_ : Inside ⟨a, b⟩ D),
      Omega.And (IsDyadic (observed.readout () ⟨D, F, a⟩ b))
        (Omega.And (Nested (F.enclosure a b)) (Modulus (F.level a b) (F.enclosure a b)))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h (.ofExtension nil) (a := .zero) (b := .zero) (by decide) (by decide)).1.ordered 0)
    (by decide)

def source : Registration arena (type_of% @integral_is_interval_stream) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@integral_is_interval_stream, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_is_interval_stream) (Realization sigIntegral) Unit Unit where
  unitName := .str ``integral_is_interval_stream "audit"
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
  readout := some (realize sigIntegral (fun _ q b => q.2.1.integral q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralIsIntervalStream

namespace IntegralLinear

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F G : StreamExtension D) {a b : FiniteRatio} (_ : Le a b)
      (_ : Inside ⟨a, b⟩ D),
      Omega.And
        (Omega.And
          (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (observed.readout ()
            ⟨D, F, a⟩ b))
            (sample (shift Omega.Nat.one) (G.integral a b))))
          (RatioInterval.Sequence.Overlap ((F.add G).integral a b)
            (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a b))
              (sample (shift Omega.Nat.one) (G.integral a b)))))
        (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap ((F.smul c).integral a b)
          (RatioInterval.Sequence.mul (const c) (F.integral a b)))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h (.ofExtension nil) (.ofExtension nil) (a := .zero) (b := .zero) (by decide)
    (by decide)).1.1.ordered 0) (by decide)

def source : Registration arena (type_of% @integral_linear) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@integral_linear, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_linear) (Realization sigIntegral) Unit Unit where
  unitName := .str ``integral_linear "audit"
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
  readout := some (realize sigIntegral (fun _ q b => q.2.1.integral q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralLinear

namespace IntegralAdditive

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D) {a c b : FiniteRatio} (_ : Le a c)
      (_ : Le c b) (_ : Inside ⟨a, b⟩ D),
      Omega.And
        (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (observed.readout () ⟨D,
          F, a⟩ c))
          (sample (shift Omega.Nat.one) (F.integral c b))))
        (RatioInterval.Sequence.Overlap (F.integral a b)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a c))
            (sample (shift Omega.Nat.one) (F.integral c b))))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h (.ofExtension nil) (a := .zero) (c := .zero) (b := .zero) (by decide) (by decide)
    (by decide)).1.ordered 0) (by decide)

def source : Registration arena (type_of% @integral_additive) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@integral_additive, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_additive) (Realization sigIntegral) Unit Unit where
  unitName := .str ``integral_additive "audit"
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
  readout := some (realize sigIntegral (fun _ q b => q.2.1.integral q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralAdditive

namespace ValuesComparedByIntegrals

private abbrev arena : Arena where
  signature := sigValue
  Law observed := ∀ {D E : RatioInterval} (F : StreamExtension D) (G : StreamExtension E)
      {a b : FiniteRatio} (_ : Lt a b) (_ : Inside ⟨a, b⟩ D) (_ : Inside ⟨a, b⟩ E),
      Omega.And
        (Omega.Iff
          (∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (observed.readout () ⟨D, F⟩ x n).lower (G.value x
            n).upper)
          (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ → ∀ n,
            Le (F.enclosure u v n).lower (G.enclosure u v n).upper))
        (Omega.Iff
          (∀ x, Inside (point x) ⟨a, b⟩ → RatioInterval.Sequence.Overlap (F.value x) (G.value x))
          (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ →
            RatioInterval.Sequence.Overlap (F.enclosure u v) (G.enclosure u v)))

private theorem rejected_law : ¬ arena.Law rejectedValue := fun h =>
  absurd ((h (.ofExtension nil) (.ofExtension nil) (a := .zero) (b := .one) (by decide) (by decide)
    (by decide)).1.mpr ((values_compared_by_integrals (.ofExtension nil) (.ofExtension nil)
      (a := .zero) (b := .one) (by decide) (by decide) (by decide)).1.mp
        fun _ _ _ => (by decide : Le zero zero)) .zero (by decide) 0) (by decide)

def source : Registration arena (type_of% @values_compared_by_integrals) where
  actual := actualValue
  bridge := Iff.rfl
  variation := ⟨@values_compared_by_integrals, rejectedValue, rejected_law⟩
  sensitivity := sensitivity arena.Law actualValue rejectedValue rejected_law
  dependence := dependenceValue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@values_compared_by_integrals) (Realization sigValue) Unit Unit where
  unitName := .str ``values_compared_by_integrals "audit"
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
  readout := some (realize sigValue (fun _ q x => q.2.value x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ValuesComparedByIntegrals

namespace RationalValuedCase

private abbrev arena : Arena where
  signature := sigRational
  Law observed := ∀ {D : RatioInterval},
      Omega.And
        (∀ (G : Extension D) {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
          RatioInterval.Sequence.Overlap (observed.readout () ⟨D, G, a⟩ b)
            (integral G a b))
        (∀ F : StreamExtension D,
          Omega.Iff
            (Omega.Exists (fun G : Extension D => ∀ x, Inside (point x) D →
              RatioInterval.Sequence.Overlap (F.value x) ((StreamExtension.ofExtension G).value x)))
            (Omega.Exists (fun f : FiniteRatio → FiniteRatio => ∀ x, Inside (point x) D →
              ∀ n, Inside (point (f x)) (F.value x n))))

private theorem rejected_law : ¬ arena.Law rejectedRational := fun h =>
  absurd ((@h unit).1 nil (by decide : Le .zero .zero) (by decide) 0) (by decide)

def source : Registration arena (type_of% @rational_valued_case) where
  actual := actualRational
  bridge := Iff.rfl
  variation := ⟨@rational_valued_case, rejectedRational, rejected_law⟩
  sensitivity := sensitivity arena.Law actualRational rejectedRational rejected_law
  dependence := dependenceRational

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_valued_case) (Realization sigRational) Unit Unit where
  unitName := .str ``rational_valued_case "audit"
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
  readout := some (realize sigRational (fun _ q b => (StreamExtension.ofExtension q.2.1).integral
    q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalValuedCase

end

end Reg.D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
