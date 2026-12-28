import D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the enclosures of the integral of a polynomial and of a reciprocal, of the
integral, and of the interval value and the point values of a Lipschitz function. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.ComputedIntegrals

open _root_.D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt Equivalent zero dyadic natDiv)
open Omega.RatioInterval (Inside Mem Ordered point)
open Omega.RatioInterval.Sequence (IsDyadic Nested)
open Omega.RatioPolynomial (value horner slopeBound antiderivative derivativeAt)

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

private instance (I J : RatioInterval) : Decidable (RatioInterval.Inside I J) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

private instance (x : FiniteRatio) (I : RatioInterval) : Decidable (RatioInterval.Mem x I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

/-- The interval `[0, 1]`. -/
private abbrev unit : RatioInterval := ⟨.zero, .one⟩

/-- The interval extension of the zero function on `[0, 1]`. -/
private abbrev nil : Extension unit := polynomialExtension [] unit

/-- The interval extension of the identity on `[0, 1]`. -/
private abbrev same : Extension unit := polynomialExtension [.zero, .one] unit

private theorem value_nil (x : FiniteRatio) : RatioInterval.Mem .zero (nil.map.toFun (point x)) :=
  (by decide : RatioInterval.Mem .zero ⟨.zero, .zero⟩)

private abbrev sigEnclosure : Signature :=
  signature (Σ _ : List FiniteRatio, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => Nat → RatioInterval)

private def actualEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ q b => enclosure (horner q.1) q.2 b) (fun e => nomatch e)

/-- Level `n` is replaced by the point `n`. -/
private def rejectedEnclosure : Realization sigEnclosure :=
  realize sigEnclosure (fun _ _ _ n => ⟨.ofInt n, .ofInt n⟩) (fun e => nomatch e)

private theorem dependenceEnclosure : ObservationalDependence sigEnclosure actualEnclosure := by
  intro ⟨⟩
  exact ⟨⟨[.one], .zero⟩, .zero, .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigPolynomial : Signature :=
  signature (Σ _ : List FiniteRatio, FiniteRatio)
    (fun _ => FiniteRatio) (fun _ => Nat → RatioInterval)

private def actualPolynomial : Realization sigPolynomial :=
  realize sigPolynomial (fun _ q b => polynomialIntegral q.1 q.2 b) (fun e => nomatch e)

/-- Every level is replaced by the interval `[1, 2]`. -/
private def rejectedPolynomial : Realization sigPolynomial :=
  realize sigPolynomial (fun _ _ _ _ => ⟨.one, .ofInt 2⟩) (fun e => nomatch e)

private theorem dependencePolynomial : ObservationalDependence sigPolynomial actualPolynomial := by
  intro ⟨⟩
  exact ⟨⟨[.one], .zero⟩, .zero, .one, fun h =>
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

private abbrev sigLipschitz : Signature :=
  signature (Σ _ : (FiniteRatio → FiniteRatio), FiniteRatio)
    (fun _ => RatioInterval) (fun _ => RatioInterval)

private def actualLipschitz : Realization sigLipschitz :=
  realize sigLipschitz (fun _ q I => lipschitzValue q.1 q.2 I) (fun e => nomatch e)

/-- Every interval value is replaced by `[1, 1]`. -/
private def rejectedLipschitz : Realization sigLipschitz :=
  realize sigLipschitz (fun _ _ _ => ⟨.one, .one⟩) (fun e => nomatch e)

private theorem dependenceLipschitz : ObservationalDependence sigLipschitz actualLipschitz := by
  intro ⟨⟩
  exact ⟨⟨fun x => x, .zero⟩, ⟨.zero, .zero⟩, ⟨.one, .one⟩, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigPoint : Signature :=
  signature (Σ D : RatioInterval, IntervalMap D) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualPoint : Realization sigPoint :=
  realize sigPoint (fun _ q x => (q.2.toFun (point x)).lower) (fun e => nomatch e)

/-- Every value is replaced by the argument. -/
private def rejectedPoint : Realization sigPoint :=
  realize sigPoint (fun _ _ x => x) (fun e => nomatch e)

private theorem dependencePoint : ObservationalDependence sigPoint actualPoint := by
  intro ⟨⟩
  exact ⟨⟨unit, same.map⟩, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigReciprocal : Signature :=
  signature (FiniteRatio) (fun _ => FiniteRatio) (fun _ => Nat → RatioInterval)

private def actualReciprocal : Realization sigReciprocal :=
  realize sigReciprocal (fun _ a b => enclosure RatioInterval.inv a b) (fun e => nomatch e)

/-- Level `n` is replaced by the point `n`. -/
private def rejectedReciprocal : Realization sigReciprocal :=
  realize sigReciprocal (fun _ _ _ n => ⟨.ofInt n, .ofInt n⟩) (fun e => nomatch e)

private theorem dependenceReciprocal : ObservationalDependence sigReciprocal actualReciprocal := by
  intro ⟨⟩
  exact ⟨.one, .one, (.ofInt 2), fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

namespace PolynomialEnclosures

private abbrev arena : Arena where
  signature := sigEnclosure
  Law observed := ∀ (p : Omega.List FiniteRatio) {a b : FiniteRatio} (_ : Le a b),
      Omega.And (Nested (observed.readout () ⟨p, a⟩ b))
        (∀ n,
          Omega.And (Le (enclosure (horner p) a b n).width.abs
              (((slopeBound p ⟨a, b⟩).mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))
            (Mem ((value (antiderivative p) b).sub (value (antiderivative p) a))
              (enclosure (horner p) a b n)))

private theorem rejected_law : ¬ arena.Law rejectedEnclosure := fun h =>
  absurd ((h [] (a := .zero) (b := .one) (by decide)).1 0 1 (Nat.zero_le 1)) (by decide)

def source : Registration arena (type_of% @polynomial_enclosures) where
  actual := actualEnclosure
  bridge := Iff.rfl
  variation := ⟨@polynomial_enclosures, rejectedEnclosure, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEnclosure rejectedEnclosure rejected_law
  dependence := dependenceEnclosure

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polynomial_enclosures) (Realization sigEnclosure) Unit Unit where
  unitName := .str ``polynomial_enclosures "audit"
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
  readout := some (realize sigEnclosure (fun _ q b => enclosure (horner q.1) q.2 b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PolynomialEnclosures

namespace PolynomialIntegral

private abbrev arena : Arena where
  signature := sigPolynomial
  Law observed := ∀ (p : Omega.List FiniteRatio) {a b : FiniteRatio} (_ : Le a b),
      Omega.And (IsDyadic (observed.readout () ⟨p, a⟩ b))
        (Omega.And
          (∀ x, Omega.Iff (∀ k, Mem x (polynomialIntegral p a b k))
            (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a))))
          (∀ x, Equivalent (derivativeAt Omega.Nat.one (antiderivative p) x) (value p x)))

private theorem rejected_law : ¬ arena.Law rejectedPolynomial := fun h =>
  absurd ((h [] (a := .zero) (b := .one) (by decide)).1.rate 1) (by decide)

def source : Registration arena (type_of% @polynomial_integral) where
  actual := actualPolynomial
  bridge := Iff.rfl
  variation := ⟨@polynomial_integral, rejectedPolynomial, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPolynomial rejectedPolynomial rejected_law
  dependence := dependencePolynomial

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polynomial_integral) (Realization sigPolynomial) Unit Unit where
  unitName := .str ``polynomial_integral "audit"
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
  readout := some (realize sigPolynomial (fun _ q b => polynomialIntegral q.1 q.2 b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PolynomialIntegral

namespace ExtensionOfPolynomialIntegral

private abbrev arena : Arena where
  signature := sigIntegral
  Law observed := ∀ (p : Omega.List FiniteRatio) {D : RatioInterval} (F : Extension D)
      {a b : FiniteRatio} (_ : Le a b) (_ : Inside ⟨a, b⟩ D)
      (_ : ∀ x, Le a x → Le x b → Mem (value p x) (F.map.toFun (point x))) (x : FiniteRatio),
      Omega.Iff (∀ k, Mem x ((observed.readout () ⟨D, F, a⟩ b) k))
        (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a)))

private theorem rejected_law : ¬ arena.Law rejectedIntegral := fun h =>
  absurd ((h [] nil (a := .zero) (b := .one) (by decide) (by decide) (fun x _ _ => value_nil x)
    .one).mp
    fun _ => (by decide : Mem .one ⟨.one, .ofInt 2⟩)) (by decide)

def source : Registration arena (type_of% @extension_of_polynomial_integral) where
  actual := actualIntegral
  bridge := Iff.rfl
  variation := ⟨@extension_of_polynomial_integral, rejectedIntegral, rejected_law⟩
  sensitivity := sensitivity arena.Law actualIntegral rejectedIntegral rejected_law
  dependence := dependenceIntegral

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extension_of_polynomial_integral) (Realization sigIntegral) Unit Unit where
  unitName := .str ``extension_of_polynomial_integral "audit"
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
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "arg", "fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExtensionOfPolynomialIntegral

namespace LipschitzFunctionIntegral

private abbrev arena : Arena where
  signature := sigLipschitz
  Law observed := ∀ (f : FiniteRatio → FiniteRatio) {a b L : FiniteRatio} (_ : Le a b)
      (hL : Le zero L) (h : Lipschitz f L ⟨a, b⟩),
      Omega.And
        (∀ I, Inside I ⟨a, b⟩ → ∀ x, Inside (point x) I → Mem (f x) (observed.readout () ⟨f, L⟩ I))
        (Omega.And (IsDyadic (integral (lipschitzExtension ⟨a, b⟩ f L hL h) a b))
          (∀ n, Equivalent (enclosure (lipschitzValue f L) a b n).width.abs
            ((L.mul ((b.sub a).mul (b.sub a))).mul (dyadic n))))

private theorem rejected_law : ¬ arena.Law rejectedLipschitz := fun h =>
  absurd ((h (fun _ => .zero) (a := .zero) (b := .zero) (L := .one) (by decide) (by decide)
    fun x y _ _ => FiniteRatio.le_congr
      (FiniteRatio.equivalent_symm (FiniteRatio.abs_congr (FiniteRatio.sub_self _)))
      (FiniteRatio.equivalent_refl _)
      (FiniteRatio.mul_nonneg (by decide) (FiniteRatio.abs_nonneg _))).1 ⟨.zero, .zero⟩ (by decide)
        .zero (by decide)) (by decide)

def source : Registration arena (type_of% @lipschitz_function_integral) where
  actual := actualLipschitz
  bridge := Iff.rfl
  variation := ⟨@lipschitz_function_integral, rejectedLipschitz, rejected_law⟩
  sensitivity := sensitivity arena.Law actualLipschitz rejectedLipschitz rejected_law
  dependence := dependenceLipschitz

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lipschitz_function_integral) (Realization sigLipschitz) Unit Unit where
  unitName := .str ``lipschitz_function_integral "audit"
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
  readout := some (realize sigLipschitz (fun _ q I => lipschitzValue q.1 q.2 I) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LipschitzFunctionIntegral

namespace LipschitzConditionOfLinearWidth

private abbrev arena : Arena where
  signature := sigPoint
  Law observed := ∀ {D : RatioInterval} (F : IntervalMap D) {M : FiniteRatio}
      (_ : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)),
      Lipschitz (fun x => (observed.readout () ⟨D, F⟩ x)) M D

private theorem rejected_law : ¬ arena.Law rejectedPoint := fun h =>
  absurd (h nil.map (M := .zero) (fun _ _ _ => FiniteRatio.le_of_equivalent
    (FiniteRatio.equivalent_symm (FiniteRatio.zero_mul _))) .zero .one (by decide) (by decide))
      (by decide)

def source : Registration arena (type_of% @lipschitz_condition_of_linear_width) where
  actual := actualPoint
  bridge := Iff.rfl
  variation := ⟨@lipschitz_condition_of_linear_width, rejectedPoint, rejected_law⟩
  sensitivity := sensitivity arena.Law actualPoint rejectedPoint rejected_law
  dependence := dependencePoint

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lipschitz_condition_of_linear_width) (Realization sigPoint) Unit Unit where
  unitName := .str ``lipschitz_condition_of_linear_width "audit"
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
  readout := some (realize sigPoint (fun _ q x => (q.2.toFun (point x)).lower) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LipschitzConditionOfLinearWidth

namespace ReciprocalIntegral

private abbrev arena : Arena where
  signature := sigReciprocal
  Law observed := ∀ {a b : FiniteRatio} (ha : Lt zero a) (_ : Le a b),
      Omega.And (Nested (observed.readout () a b))
        (Omega.And
          (∀ n, Equivalent (enclosure RatioInterval.inv a b n).width.abs
            (((a.mul b).inv.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))
          (IsDyadic (integral (reciprocalExtension ⟨a, b⟩ ha) a b)))

private theorem rejected_law : ¬ arena.Law rejectedReciprocal := fun h =>
  absurd ((h (a := .one) (b := .one) (by decide) (by decide)).1 0 1 (Nat.zero_le 1)) (by decide)

def source : Registration arena (type_of% @reciprocal_integral) where
  actual := actualReciprocal
  bridge := Iff.rfl
  variation := ⟨@reciprocal_integral, rejectedReciprocal, rejected_law⟩
  sensitivity := sensitivity arena.Law actualReciprocal rejectedReciprocal rejected_law
  dependence := dependenceReciprocal

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reciprocal_integral) (Realization sigReciprocal) Unit Unit where
  unitName := .str ``reciprocal_integral "audit"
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
  readout := some (realize sigReciprocal (fun _ a b => enclosure RatioInterval.inv a b) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReciprocalIntegral

end

end Reg.D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
