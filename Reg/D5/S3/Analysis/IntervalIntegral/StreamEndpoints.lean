import D5.S3.Analysis.IntervalIntegral.StreamEndpoints
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the enclosures of an integral, of the indefinite integral and of the integral
between streams. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.StreamEndpoints

open _root_.D5.S3.Analysis.IntervalIntegral.StreamEndpoints
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt zero)
open Omega.RatioInterval (Inside Ordered point)
open Omega.Integral (span)
open Omega.RatioInterval.Sequence (Convergent IsDyadic const isDyadic_const sample shift)

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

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

/-- The stream extension of the zero function on `[0, 1]`. -/
private abbrev nil : StreamExtension unit := .ofExtension
  { map := ⟨fun _ => point .zero, fun _ _ _ => by decide, fun _ _ _ _ _ => by decide⟩
    precision := fun ε => ε
    precision_pos := fun _ h => h
    narrow := fun _ _ h _ _ _ => h.1 }

/-- The stream extension of the function with the constant value one on `[0, 1]`. -/
private abbrev full : StreamExtension unit := .ofExtension
  { map := ⟨fun _ => point .one, fun _ _ _ => by decide, fun _ _ _ _ _ => by decide⟩
    precision := fun ε => ε
    precision_pos := fun _ h => h
    narrow := fun _ _ h _ _ _ => h.1 }

private theorem same_zero : RatioInterval.Sequence.Overlap (const .zero) (const .zero) := fun _ =>
  (by decide : RatioInterval.Overlap (point .zero) (point .zero))

private abbrev sigEnclosure : Signature :=
  signature (Σ D : RatioInterval, Σ _ : StreamExtension D, FiniteRatio) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ q y => q.2.1.enclosure q.2.2 y) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceEnclosure : ObservationalDependence sigEnclosure actualEnclosure := by
  intro ⟨⟩
  exact ⟨⟨unit, full, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigValue : Signature :=
  signature (FiniteRatio → Nat → RatioInterval) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualValue : Realization sigValue :=
  realize sigValue (fun _ G x => G x) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedValue : Realization sigValue :=
  realize sigValue (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceValue : ObservationalDependence sigValue actualValue := by
  intro ⟨⟩
  exact ⟨fun x _ => point x, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigIndefinite : Signature :=
  signature (Σ D : RatioInterval, StreamExtension D) (fun _ => FiniteRatio)
    (fun _ => Nat → RatioInterval)

private def actualIndefinite : Realization sigIndefinite :=
  realize sigIndefinite (fun _ q x => q.2.indefinite.value x) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedIndefinite : Realization sigIndefinite :=
  realize sigIndefinite (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceIndefinite : ObservationalDependence sigIndefinite actualIndefinite := by
  intro ⟨⟩
  exact ⟨⟨unit, full⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigBetween : Signature :=
  signature (Σ D : RatioInterval, Σ _ : StreamExtension D, Nat → RatioInterval) (fun _ => Nat →
    RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualBetween : Realization sigBetween :=
  realize sigBetween (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedBetween : Realization sigBetween :=
  realize sigBetween (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceBetween : ObservationalDependence sigBetween actualBetween := by
  intro ⟨⟩
  exact ⟨⟨unit, full, const .zero⟩, const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigBetweenFive : Signature :=
  signature (Σ D : RatioInterval, Σ _ : StreamExtension D, Nat → RatioInterval) (fun _ => Nat →
    RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualBetweenFive : Realization sigBetweenFive :=
  realize sigBetweenFive (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedBetweenFive : Realization sigBetweenFive :=
  realize sigBetweenFive (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceBetweenFive : ObservationalDependence sigBetweenFive actualBetweenFive :=
  by
  intro ⟨⟩
  exact ⟨⟨unit, full, const .zero⟩, const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigDifference : Signature :=
  signature (Σ D : RatioInterval, Σ _ : StreamExtension D, Nat → RatioInterval) (fun _ => Nat →
    RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualDifference : Realization sigDifference :=
  realize sigDifference (fun _ q y => q.2.1.differenceBetween y q.2.2) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedDifference : Realization sigDifference :=
  realize sigDifference (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceDifference : ObservationalDependence sigDifference actualDifference := by
  intro ⟨⟩
  exact ⟨⟨unit, full.indefinite, const .zero⟩, const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

namespace PrimitiveIffIntegralDifferences

private abbrev arena : Arena where
  signature := sigEnclosure
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D)
      {G : FiniteRatio → Omega.Nat → RatioInterval} {E : RatioInterval} (_ : Inside E D)
      (_ : ∀ x, Inside (point x) E → Convergent (G x)),
      Omega.Iff (F.Primitive G E)
        (∀ x y, Le x y → Inside ⟨x, y⟩ E → RatioInterval.Sequence.Overlap (observed.readout () ⟨D,
          F, x⟩ y)
          (RatioInterval.Sequence.add (G y) (RatioInterval.Sequence.neg (G x))))

private theorem rejected_law : ¬ arena.Law rejectedEnclosure := fun h =>
  absurd ((h nil (G := nil.indefinite.value) (E := unit) (by decide)
    (fun _ hx => nil.indefinite.convergent_value hx)).mp (indefinite_integral nil).2.1 .zero .zero
      (by decide) (by decide) 0) (by decide)

def source : Registration arena (type_of% @primitive_iff_integral_differences) where
  actual := actualEnclosure
  bridge := Iff.rfl
  variation := ⟨@primitive_iff_integral_differences, rejectedEnclosure, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEnclosure rejectedEnclosure rejected_law
  dependence := dependenceEnclosure

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primitive_iff_integral_differences) (Realization sigEnclosure) Unit Unit where
  unitName := .str ``primitive_iff_integral_differences "audit"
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
  readout := some (realize sigEnclosure (fun _ q y => q.2.1.enclosure q.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimitiveIffIntegralDifferences

namespace PrimitivesDifferByConstant

private abbrev arena : Arena where
  signature := sigValue
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D)
      {G H : FiniteRatio → Omega.Nat → RatioInterval} {E : RatioInterval} (_ : Inside E D)
      (_ : ∀ x, Inside (point x) E → Convergent (G x))
      (_ : ∀ x, Inside (point x) E → Convergent (H x)) (_ : F.Primitive G E) (_ : F.Primitive H E)
      {p q : FiniteRatio} (_ : Inside (point p) E) (_ : Inside (point q) E),
      RatioInterval.Sequence.Overlap
        (RatioInterval.Sequence.add (observed.readout () G q) (RatioInterval.Sequence.neg (H q)))
        (RatioInterval.Sequence.add (G p) (RatioInterval.Sequence.neg (H p)))

private theorem rejected_law : ¬ arena.Law rejectedValue := fun h =>
  have values : ∀ x, Inside (point x) unit → Convergent (nil.indefinite.value x) :=
    fun _ hx => nil.indefinite.convergent_value hx
  have primitive := (indefinite_integral nil).2.1
  absurd (h nil (G := nil.indefinite.value) (H := nil.indefinite.value) (E := unit) (by decide)
    values values primitive primitive (p := .zero) (q := .zero) (by decide) (by decide) 0)
    (by decide)

def source : Registration arena (type_of% @primitives_differ_by_constant) where
  actual := actualValue
  bridge := Iff.rfl
  variation := ⟨@primitives_differ_by_constant, rejectedValue, rejected_law⟩
  sensitivity := sensitivity arena.Law actualValue rejectedValue rejected_law
  dependence := dependenceValue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primitives_differ_by_constant) (Realization sigValue) Unit Unit where
  unitName := .str ``primitives_differ_by_constant "audit"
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
  readout := some (realize sigValue (fun _ G x => G x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimitivesDifferByConstant

namespace IndefiniteIntegral

private abbrev arena : Arena where
  signature := sigIndefinite
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D),
      Omega.And
        (∀ {x : FiniteRatio}, Inside (point x) D →
          RatioInterval.Sequence.Overlap (F.enclosure D.lower x) (observed.readout () ⟨D, F⟩ x))
        (Omega.And (F.Primitive F.indefinite.value D)
          (∀ {e x y : FiniteRatio}, Lt zero e → Inside (point x) D → Inside (point y) D →
            Le (x.sub y).abs (F.precision e) → ∀ {n : Omega.Nat}, Omega.Nat.le (F.stage e) n →
              Omega.And
                (Omega.And (Le ((F.map n).toFun (span (point x) (point y))).width e)
                  (Omega.And (Inside (F.value x n) ((F.map n).toFun (span (point x) (point y))))
                    (Inside (F.value y n) ((F.map n).toFun (span (point x) (point y))))))
                (RatioInterval.Overlap ((F.indefinite.value y n).add (F.indefinite.value x n).neg)
                  ((point (y.sub x)).mul ((F.map n).toFun (span (point x) (point y)))))))

private theorem rejected_law : ¬ arena.Law rejectedIndefinite := fun h =>
  absurd ((h nil).1 (x := .zero) (by decide) 0) (by decide)

def source : Registration arena (type_of% @indefinite_integral) where
  actual := actualIndefinite
  bridge := Iff.rfl
  variation := ⟨@indefinite_integral, rejectedIndefinite, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIndefinite rejectedIndefinite rejected_law
  dependence := dependenceIndefinite

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@indefinite_integral) (Realization sigIndefinite) Unit Unit where
  unitName := .str ``indefinite_integral "audit"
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
  readout := some (realize sigIndefinite (fun _ q x => q.2.indefinite.value x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndefiniteIntegral

namespace IntegralBetweenStreams

private abbrev arena : Arena where
  signature := sigBetween
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D) (_ : Ordered D),
      Omega.And
        (∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
          IsDyadic (observed.readout () ⟨D, F, x⟩ y))
        (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
          RatioInterval.Sequence.Overlap (F.integralBetween (const a) (const b))
            (F.integral a b))

private theorem rejected_law : ¬ arena.Law rejectedBetween := fun h =>
  absurd (((h nil (by decide)).1 (isDyadic_const .zero) (isDyadic_const .zero)).ordered 0) (by
    decide)

def source : Registration arena (type_of% @integral_between_streams) where
  actual := actualBetween
  bridge := Iff.rfl
  variation := ⟨@integral_between_streams, rejectedBetween, rejected_law⟩
  sensitivity := sensitivity arena.Law actualBetween rejectedBetween rejected_law
  dependence := dependenceBetween

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_between_streams) (Realization sigBetween) Unit Unit where
  unitName := .str ``integral_between_streams "audit"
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
  readout := some (realize sigBetween (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralBetweenStreams

namespace BetweenStreamsDependsOnNumbers

private abbrev arena : Arena where
  signature := sigBetweenFive
  Law observed := ∀ {D : RatioInterval} (F G : StreamExtension D) (_ : Ordered D)
      (_ : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
      {x x' y y' : Omega.Nat → RatioInterval} (_ : IsDyadic x) (_ : IsDyadic x') (_ : IsDyadic y)
      (_ : IsDyadic y') (_ : RatioInterval.Sequence.Overlap x x')
      (_ : RatioInterval.Sequence.Overlap y y'),
      RatioInterval.Sequence.Overlap (observed.readout () ⟨D, F, x⟩ y) (G.integralBetween x' y')

private theorem rejected_law : ¬ arena.Law rejectedBetweenFive := fun h =>
  absurd (h nil nil (by decide) (fun _ _ _ => (by decide : RatioInterval.Overlap (point .zero)
    (point .zero))) (isDyadic_const .zero) (isDyadic_const .zero) (isDyadic_const .zero)
      (isDyadic_const .zero) same_zero same_zero 0) (by decide)

def source : Registration arena (type_of% @between_streams_depends_on_numbers) where
  actual := actualBetweenFive
  bridge := Iff.rfl
  variation := ⟨@between_streams_depends_on_numbers, rejectedBetweenFive, rejected_law⟩
  sensitivity := sensitivity arena.Law actualBetweenFive rejectedBetweenFive rejected_law
  dependence := dependenceBetweenFive

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@between_streams_depends_on_numbers) (Realization sigBetweenFive) Unit Unit where
  unitName := .str ``between_streams_depends_on_numbers "audit"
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
  readout := some (realize sigBetweenFive (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BetweenStreamsDependsOnNumbers

namespace BetweenStreamsAdditive

private abbrev arena : Arena where
  signature := sigBetween
  Law observed := ∀ {D : RatioInterval} (F : StreamExtension D) (_ : Ordered D)
      {x y z : Omega.Nat → RatioInterval} (_ : IsDyadic x) (_ : IsDyadic y) (_ : IsDyadic z),
      Omega.And
        (Omega.And
          (IsDyadic (RatioInterval.Sequence.add
            (sample (shift Omega.Nat.one) (observed.readout () ⟨D, F, x⟩ y))
            (sample (shift Omega.Nat.one) (F.integralBetween y z))))
          (RatioInterval.Sequence.Overlap (F.integralBetween x z)
            (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integralBetween x y))
              (sample (shift Omega.Nat.one) (F.integralBetween y z)))))
        (RatioInterval.Sequence.Same (F.integralBetween y x)
          (RatioInterval.Sequence.neg (F.integralBetween x y)))

private theorem rejected_law : ¬ arena.Law rejectedBetween := fun h =>
  absurd ((h nil (by decide) (isDyadic_const .zero) (isDyadic_const .zero) (isDyadic_const
    .zero)).1.1.ordered 0) (by decide)

def source : Registration arena (type_of% @between_streams_additive) where
  actual := actualBetween
  bridge := Iff.rfl
  variation := ⟨@between_streams_additive, rejectedBetween, rejected_law⟩
  sensitivity := sensitivity arena.Law actualBetween rejectedBetween rejected_law
  dependence := dependenceBetween

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@between_streams_additive) (Realization sigBetween) Unit Unit where
  unitName := .str ``between_streams_additive "audit"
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
  readout := some (realize sigBetween (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BetweenStreamsAdditive

namespace BetweenStreamsLinear

private abbrev arena : Arena where
  signature := sigBetween
  Law observed := ∀ {D : RatioInterval} (F G : StreamExtension D) (_ : Ordered D)
      {x y : Omega.Nat → RatioInterval} (_ : IsDyadic x) (_ : IsDyadic y),
      Omega.And
        (Omega.And
          (IsDyadic (RatioInterval.Sequence.add
            (sample (shift Omega.Nat.one) (observed.readout () ⟨D, F, x⟩ y))
            (sample (shift Omega.Nat.one) (G.integralBetween x y))))
          (RatioInterval.Sequence.Overlap ((F.add G).integralBetween x y)
            (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integralBetween x y))
              (sample (shift Omega.Nat.one) (G.integralBetween x y)))))
        (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap ((F.smul c).integralBetween x y)
          (RatioInterval.Sequence.mul (const c) (F.integralBetween x y)))

private theorem rejected_law : ¬ arena.Law rejectedBetween := fun h =>
  absurd ((h nil nil (by decide) (isDyadic_const .zero) (isDyadic_const .zero)).1.1.ordered 0) (by
    decide)

def source : Registration arena (type_of% @between_streams_linear) where
  actual := actualBetween
  bridge := Iff.rfl
  variation := ⟨@between_streams_linear, rejectedBetween, rejected_law⟩
  sensitivity := sensitivity arena.Law actualBetween rejectedBetween rejected_law
  dependence := dependenceBetween

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@between_streams_linear) (Realization sigBetween) Unit Unit where
  unitName := .str ``between_streams_linear "audit"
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
  readout := some (realize sigBetween (fun _ q y => q.2.1.integralBetween q.2.2 y) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BetweenStreamsLinear

namespace BetweenStreamsPrimitive

private abbrev arena : Arena where
  signature := sigDifference
  Law observed := ∀ {D : RatioInterval} (F G : StreamExtension D) (_ : Ordered D)
      (_ : F.Primitive G.value D) {x y : Omega.Nat → RatioInterval} (_ : IsDyadic x)
      (_ : IsDyadic y),
      Omega.And (IsDyadic (observed.readout () ⟨D, G, x⟩ y))
        (RatioInterval.Sequence.Overlap (F.integralBetween x y) (G.differenceBetween y x))

private theorem rejected_law : ¬ arena.Law rejectedDifference := fun h =>
  absurd ((h nil nil.indefinite (by decide) (indefinite_integral nil).2.1 (isDyadic_const .zero)
    (isDyadic_const .zero)).1.ordered 0) (by decide)

def source : Registration arena (type_of% @between_streams_primitive) where
  actual := actualDifference
  bridge := Iff.rfl
  variation := ⟨@between_streams_primitive, rejectedDifference, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDifference rejectedDifference rejected_law
  dependence := dependenceDifference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@between_streams_primitive) (Realization sigDifference) Unit Unit where
  unitName := .str ``between_streams_primitive "audit"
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
  readout := some (realize sigDifference (fun _ q y => q.2.1.differenceBetween y q.2.2) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.StreamEndpoints
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BetweenStreamsPrimitive

end

end Reg.D5.S3.Analysis.IntervalIntegral.StreamEndpoints
