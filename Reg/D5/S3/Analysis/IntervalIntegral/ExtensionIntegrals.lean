import D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the enclosures of the integral, of the integral itself and of the value of an
interval extension at a point. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals

open _root_.D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt Equivalent zero dyadic)
open Omega.RatioInterval (Inside Mem Ordered Same point)
open Omega.RatioInterval.Sequence (IsDyadic Nested sample shift)

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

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

private theorem value_nil (x : FiniteRatio) : RatioInterval.Mem .zero (nil.map.toFun (point x)) :=
  (by decide : RatioInterval.Mem .zero ⟨.zero, .zero⟩)

private abbrev sigEnclosure : Signature :=
  signature (Σ D : RatioInterval, Σ _ : IntervalMap D, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => Nat → RatioInterval)

private def actualEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ q b => enclosure q.2.1.toFun q.2.2 b) (fun e => nomatch e)

/-- Level `n` is replaced by the point `n`. -/
private def rejectedEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ _ _ n => ⟨.ofInt n, .ofInt n⟩) (fun e => nomatch e)

private theorem dependenceEnclosure : ObservationalDependence sigEnclosure actualEnclosure := by
  intro ⟨⟩
  exact ⟨⟨unit, same.map, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigIntegral : Signature :=
  signature (Σ D : RatioInterval, Σ _ : Extension D, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => Nat → RatioInterval)

private def actualIntegral : Realization sigIntegral :=
  realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e)

/-- Every level is replaced by the interval `[1, 2]`. -/
private def rejectedIntegral : Realization sigIntegral :=
  realize sigIntegral (fun _ _ _ _ => ⟨.one, .ofInt 2⟩) (fun e => nomatch e)

private theorem dependenceIntegral : ObservationalDependence sigIntegral actualIntegral := by
  intro ⟨⟩
  exact ⟨⟨unit, same, .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigPoint : Signature :=
  signature (Σ D : RatioInterval, Extension D) (fun _ => FiniteRatio) (fun _ => RatioInterval)

private def actualPoint : Realization sigPoint :=
  realize sigPoint (fun _ q x => q.2.map.toFun (point x)) (fun e => nomatch e)

/-- Every value is replaced by the interval `[0, 1]`. -/
private def rejectedPoint : Realization sigPoint :=
  realize sigPoint (fun _ _ _ => ⟨.zero, .one⟩) (fun e => nomatch e)

private theorem dependencePoint : ObservationalDependence sigPoint actualPoint := by
  intro ⟨⟩
  exact ⟨⟨unit, same⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

namespace EnclosuresNestedAndNarrow

private abbrev arena : Arena where
  signature := sigEnclosure
  Law observed := ∀ {D : RatioInterval} (F : IntervalMap D) {a b : FiniteRatio} (_ : Le a b)
      (_ : Inside ⟨a, b⟩ D),
      Omega.And (Nested (observed.readout () ⟨D, F, a⟩ b))
        (∀ M : FiniteRatio,
          (∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) →
            ∀ n, Le (enclosure F.toFun a b n).width.abs
              ((M.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))

private theorem rejected_law : ¬ arena.Law rejectedEnclosure := fun h =>
  absurd ((h nil.map (a := .zero) (b := .one) (by decide) (by decide)).1 0 1 (Nat.zero_le 1))
    (by decide)

def source : Registration arena (type_of% @enclosures_nested_and_narrow) where
  actual := actualEnclosure
  bridge := Iff.rfl
  variation := ⟨@enclosures_nested_and_narrow, rejectedEnclosure, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEnclosure rejectedEnclosure rejected_law
  dependence := dependenceEnclosure

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@enclosures_nested_and_narrow) (Realization sigEnclosure) Unit Unit where
  unitName := .str ``enclosures_nested_and_narrow "audit"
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
  readout := some (realize sigEnclosure (fun _ q b => enclosure q.2.1.toFun q.2.2 b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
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

end EnclosuresNestedAndNarrow

namespace IntegralIsIntervalStream

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F : Extension D) {a b : FiniteRatio} (_ : Le a b)
      (_ : Inside ⟨a, b⟩ D),
      Omega.And (IsDyadic (observed.readout () ⟨D, F, a⟩ b))
        (RatioInterval.Sequence.Modulus (level F a b) (enclosure F.map.toFun a b))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h nil (a := .zero) (b := .one) (by decide) (by decide)).1.rate 1) (by decide)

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
  readout := some (realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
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

namespace ExtensionHasRationalPointValues

private abbrev arena : Arena where
  signature := sigPoint
  Law observed := ∀ {D : RatioInterval} (F : Extension D) {x : FiniteRatio}
      (_ : Inside (point x) D),
      Same (observed.readout () ⟨D, F⟩ x) (point (F.map.toFun (point x)).lower)

private theorem rejected_law : ¬ arena.Law rejectedPoint := fun h =>
  absurd (h nil (x := .zero) (by decide)).2 (by decide)

def source : Registration arena (type_of% @extension_has_rational_point_values) where
  actual := actualPoint
  bridge := Iff.rfl
  variation := ⟨@extension_has_rational_point_values, rejectedPoint, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPoint rejectedPoint rejected_law
  dependence := dependencePoint

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extension_has_rational_point_values) (Realization sigPoint) Unit Unit where
  unitName := .str ``extension_has_rational_point_values "audit"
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
  readout := some (realize sigPoint (fun _ q x => q.2.map.toFun (point x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExtensionHasRationalPointValues

namespace IntegralMonotone

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F G : Extension D) {f g : FiniteRatio → FiniteRatio}
      {a b : FiniteRatio} (_ : Le a b) (_ : Inside ⟨a, b⟩ D)
      (_ : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
      (_ : ∀ x, Le a x → Le x b → Mem (g x) (G.map.toFun (point x)))
      (_ : ∀ x, Le a x → Le x b → Le (f x) (g x)) (k m : Omega.Nat),
      Le ((observed.readout () ⟨D, F, a⟩ b) k).lower (integral G a b m).upper

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd (h nil nil (f := fun _ => .zero) (g := fun _ => .zero) (a := .zero) (b := .zero) (by
    decide)
    (by decide) (fun x _ _ => value_nil x) (fun x _ _ => value_nil x)
    (fun _ _ _ => (by decide : Le zero zero)) 0 0) (by decide)

def source : Registration arena (type_of% @integral_monotone) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@integral_monotone, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_monotone) (Realization sigIntegral) Unit Unit where
  unitName := .str ``integral_monotone "audit"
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
  readout := some (realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralMonotone

namespace IntegralDependsOnPointValues

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F G : Extension D) {f : FiniteRatio → FiniteRatio}
      {a b : FiniteRatio} (_ : Le a b) (_ : Inside ⟨a, b⟩ D)
      (_ : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
      (_ : ∀ x, Le a x → Le x b → Mem (f x) (G.map.toFun (point x))),
      RatioInterval.Sequence.Overlap (observed.readout () ⟨D, F, a⟩ b) (integral G a b)

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd (h nil nil (f := fun _ => .zero) (a := .zero) (b := .zero) (by decide) (by decide)
    (fun x _ _ => value_nil x) (fun x _ _ => value_nil x) 0).1 (by decide)

def source : Registration arena (type_of% @integral_depends_on_point_values) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@integral_depends_on_point_values, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_depends_on_point_values) (Realization sigIntegral) Unit Unit where
  unitName := .str ``integral_depends_on_point_values "audit"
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
  readout := some (realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralDependsOnPointValues

namespace IntegralLinear

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ {D : RatioInterval} (F G : Extension D) {a b : FiniteRatio} (_ : Le a b)
      (_ : Inside ⟨a, b⟩ D),
      Omega.And
        (Omega.And
          (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (observed.readout ()
            ⟨D, F, a⟩ b))
            (sample (shift Omega.Nat.one) (integral G a b))))
          (RatioInterval.Sequence.Overlap (integral (F.add G) a b)
            (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a b))
              (sample (shift Omega.Nat.one) (integral G a b)))))
        (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap (integral (F.smul c) a b)
          (RatioInterval.Sequence.mul (RatioInterval.Sequence.const c) (integral F a b)))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h nil nil (a := .zero) (b := .zero) (by decide) (by decide)).1.1.rate 1) (by decide)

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
  readout := some (realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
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
  Law observed := ∀ {D : RatioInterval} (F : Extension D) {a c b : FiniteRatio} (_ : Le a c)
      (_ : Le c b) (_ : Inside ⟨a, b⟩ D),
      Omega.And
        (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (observed.readout ()
          ⟨D, F, a⟩ c))
          (sample (shift Omega.Nat.one) (integral F c b))))
        (RatioInterval.Sequence.Overlap (integral F a b)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a c))
            (sample (shift Omega.Nat.one) (integral F c b))))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h nil (a := .zero) (c := .zero) (b := .zero) (by decide) (by decide) (by decide)).1.rate
    1)
    (by decide)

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
  readout := some (realize sigIntegral (fun _ q b => integral q.2.1 q.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegralAdditive

end

end Reg.D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
