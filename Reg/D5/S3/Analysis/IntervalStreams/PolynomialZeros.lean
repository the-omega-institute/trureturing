import D5.S3.Analysis.IntervalStreams.PolynomialZeros
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the repeated halving, the derivative, the quadratic polynomial and its
discriminant. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.PolynomialZeros

open _root_.D5.S3.Analysis.IntervalStreams.PolynomialZeros
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.RatioInterval
open Omega.FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open Omega.RatioPolynomial (value horner derivativeAt)
open Omega.RatioInterval.Sequence (IsDyadic Nested bisect sample shift)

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

private abbrev sigHalving : Signature :=
  signature (Σ _ : List FiniteRatio, Σ _ : FiniteRatio, FiniteRatio)
    (fun _ => Nat) (fun _ => RatioInterval)

private def actualHalving : Realization sigHalving :=
  realize sigHalving (fun _ q k => bisect (value q.1) ⟨q.2.1, q.2.2⟩ k) (fun e => nomatch e)

/-- No interval is halved. -/
private def rejectedHalving : Realization sigHalving :=
  realize sigHalving (fun _ q _ => ⟨q.2.1, q.2.2⟩) (fun e => nomatch e)

private theorem dependenceHalving : ObservationalDependence sigHalving actualHalving := by
  intro ⟨⟩
  exact ⟨⟨[.ofInt (-1)], .zero, .one⟩, 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigSlope : Signature :=
  signature (List FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualSlope : Realization sigSlope :=
  realize sigSlope (fun _ p z => derivativeAt Omega.Nat.one p z) (fun e => nomatch e)

/-- Every derivative is replaced by 1. -/
private def rejectedSlope : Realization sigSlope :=
  realize sigSlope (fun _ _ _ => .one) (fun e => nomatch e)

private theorem dependenceSlope : ObservationalDependence sigSlope actualSlope := by
  intro ⟨⟩
  exact ⟨[.zero, .zero, .one], .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigDiscriminant : Signature :=
  signature (FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actualDiscriminant : Realization sigDiscriminant :=
  realize sigDiscriminant (fun _ t d => Quadratic.discriminant t d) (fun e => nomatch e)

/-- Every discriminant is replaced by 1. -/
private def rejectedDiscriminant : Realization sigDiscriminant :=
  realize sigDiscriminant (fun _ _ _ => .one) (fun e => nomatch e)

private theorem dependenceDiscriminant : ObservationalDependence sigDiscriminant actualDiscriminant
  := by
  intro ⟨⟩
  exact ⟨.zero, .zero, .one, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigValue : Signature :=
  signature (FiniteRatio) (fun _ => FiniteRatio) (fun _ => FiniteRatio → FiniteRatio)

private def actualValue : Realization sigValue :=
  realize sigValue (fun _ t d => Quadratic.value t d) (fun e => nomatch e)

/-- The quadratic polynomial is replaced by zero. -/
private def rejectedValue : Realization sigValue :=
  realize sigValue (fun _ _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceValue : ObservationalDependence sigValue actualValue := by
  intro ⟨⟩
  exact ⟨.zero, .zero, .one, fun h =>
    absurd (congrArg (fun f : FiniteRatio → FiniteRatio => (f .zero).num) h) (by decide)⟩

namespace HalvingEnclosesZero

private abbrev arena : Arena where
  signature := sigHalving
  Law observed := ∀ (p : Omega.List FiniteRatio) {l r : FiniteRatio} (_ : Le l r)
      (_ : Le (value p l) zero) (_ : Le zero (value p r)),
      Omega.And
        (Omega.And
          (Omega.And (Sequence.Ordered (bisect (value p) ⟨l, r⟩)) (Nested (bisect (value p) ⟨l,
            r⟩)))
          (Omega.And
            (∀ k, Equivalent (observed.readout () ⟨p, l, r⟩ k).width ((r.sub l).mul (dyadic k)))
            (Omega.And (∀ k, Rises (value p) (bisect (value p) ⟨l, r⟩ k))
              (∀ k, Mem zero (horner p (bisect (value p) ⟨l, r⟩ k))))))
        (∀ s, Le (r.sub l) (twoPow s) → IsDyadic (sample (shift s) (bisect (value p) ⟨l, r⟩)))

private theorem rejected_law : ¬ arena.Law rejectedHalving := fun h =>
  absurd ((h [.zero, .one] (l := .zero) (r := .one) (by decide) (by decide) (by decide)).1.2.1 1)
    (by decide)

def source : Registration arena (type_of% @halving_encloses_zero) where
  actual := actualHalving
  bridge := Iff.rfl
  variation := ⟨@halving_encloses_zero, rejectedHalving, rejected_law⟩
  sensitivity := sensitivity arena.Law actualHalving rejectedHalving rejected_law
  dependence := dependenceHalving

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halving_encloses_zero) (Realization sigHalving) Unit Unit where
  unitName := .str ``halving_encloses_zero "audit"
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
  readout := some (realize sigHalving (fun _ q k => bisect (value q.1) ⟨q.2.1, q.2.2⟩ k) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialZeros
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg",
        "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalvingEnclosesZero

namespace ZeroEnclosuresOverlap

private abbrev arena : Arena where
  signature := sigSlope
  Law observed := ∀ (p : Omega.List FiniteRatio) {K : RatioInterval}
      (_ : Omega.Or (∀ z, Mem z K → Lt zero (observed.readout () p z))
      (∀ z, Mem z K → Lt (derivativeAt Omega.Nat.one p z) zero))
      {I J : Omega.Nat → RatioInterval} (_ : Sequence.Ordered I) (_ : Sequence.Ordered J)
      (_ : ∀ k, Inside (I k) K) (_ : ∀ k, Inside (J k) K) (_ : ∀ k, SignChange (value p) (I k))
      (_ : ∀ k, SignChange (value p) (J k)) (k m : Omega.Nat),
      Overlap (I k) (J m)

private theorem rejected_law : ¬ arena.Law rejectedSlope := fun h =>
  absurd (h [] (K := ⟨.zero, .one⟩) (.inl fun _ _ => (by decide : Lt zero one))
    (I := fun _ => ⟨.zero, .zero⟩) (J := fun _ => ⟨.one, .one⟩)
    (fun _ => (by decide : Le zero zero)) (fun _ => (by decide : Le one one))
    (fun _ => (by decide : Inside ⟨.zero, .zero⟩ ⟨.zero, .one⟩))
    (fun _ => (by decide : Inside ⟨.one, .one⟩ ⟨.zero, .one⟩))
    (fun _ => .inl ⟨(by decide : Le zero zero), (by decide : Le zero zero)⟩)
    (fun _ => .inl ⟨(by decide : Le zero zero), (by decide : Le zero zero)⟩) 0 0) (by decide)

def source : Registration arena (type_of% @zero_enclosures_overlap) where
  actual := actualSlope
  bridge := Iff.rfl
  variation := ⟨@zero_enclosures_overlap, rejectedSlope, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSlope rejectedSlope rejected_law
  dependence := dependenceSlope

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_enclosures_overlap) (Realization sigSlope) Unit Unit where
  unitName := .str ``zero_enclosures_overlap "audit"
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
  readout := some (realize sigSlope (fun _ p z => derivativeAt Omega.Nat.one p z) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialZeros
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroEnclosuresOverlap

namespace QuadraticZeros

private abbrev arena : Arena where
  signature := sigDiscriminant
  Law observed := ∀ (t d : FiniteRatio),
      Omega.And
        (Omega.Iff (Le zero (observed.readout () t d))
          (Omega.Exists (SignChange (Quadratic.value t d))))
        (Omega.And
          (Le zero (Quadratic.discriminant t d) → ∀ k m,
            Quadratic.Pair t d (Quadratic.lowerRoot t d k) (Quadratic.upperRoot t d m))
          (Omega.And
            (∀ k, Omega.And
              (Equivalent (Quadratic.lowerRoot t d k).width
                ((one.add (Quadratic.discriminant t d)).half.mul (dyadic k)))
              (Equivalent (Quadratic.upperRoot t d k).width
                ((one.add (Quadratic.discriminant t d)).half.mul (dyadic k))))
            (∀ S U, Quadratic.Pair t d S U →
              Omega.And (Overlap (S.add U) (point t)) (Overlap (S.mul U) (point d)))))

private theorem rejected_law : ¬ arena.Law rejectedDiscriminant := fun h =>
  absurd ((quadratic_zeros .zero .one).1.mpr ((h .zero .one).1.mp (by decide))) (by decide)

def source : Registration arena (type_of% @quadratic_zeros) where
  actual := actualDiscriminant
  bridge := Iff.rfl
  variation := ⟨@quadratic_zeros, rejectedDiscriminant, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDiscriminant rejectedDiscriminant rejected_law
  dependence := dependenceDiscriminant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_zeros) (Realization sigDiscriminant) Unit Unit where
  unitName := .str ``quadratic_zeros "audit"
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
  readout := some (realize sigDiscriminant (fun _ t d => Quadratic.discriminant t d) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialZeros
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticZeros

namespace QuadraticZerosSeparateIff

private abbrev arena : Arena where
  signature := sigDiscriminant
  Law observed := ∀ {t d : FiniteRatio} {S U : RatioInterval} (_ : Quadratic.Pair t d S U),
      Omega.Iff (Omega.Not (Equivalent (observed.readout () t d) zero))
        (∀ k m, Omega.Nat.le (Quadratic.separationLevel t d (S.width.add U.width)) k →
          Omega.Nat.le (Quadratic.separationLevel t d (S.width.add U.width)) m →
            Lt (bisect (fun x => (Quadratic.value t d x).neg) S k).upper
              (bisect (Quadratic.value t d) U m).lower)

private theorem rejected_law : ¬ arena.Law rejectedDiscriminant := fun h =>
  have pair := (quadratic_zeros .zero .zero).2.1 (by decide) 0 0
  absurd (by decide : Equivalent (Quadratic.discriminant .zero .zero) .zero)
    ((quadratic_zeros_separate_iff pair).mpr ((h pair).mp (by decide : ¬ Equivalent one zero)))

def source : Registration arena (type_of% @quadratic_zeros_separate_iff) where
  actual := actualDiscriminant
  bridge := Iff.rfl
  variation := ⟨@quadratic_zeros_separate_iff, rejectedDiscriminant, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDiscriminant rejectedDiscriminant rejected_law
  dependence := dependenceDiscriminant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_zeros_separate_iff) (Realization sigDiscriminant) Unit Unit where
  unitName := .str ``quadratic_zeros_separate_iff "audit"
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
  readout := some (realize sigDiscriminant (fun _ t d => Quadratic.discriminant t d) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialZeros
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticZerosSeparateIff

namespace QuadraticEnclosuresOverlap

private abbrev arena : Arena where
  signature := sigValue
  Law observed := ∀ (t d : FiniteRatio) (I J : RatioInterval) (_ : Ordered I) (_ : Ordered J)
      (_ : SignChange (observed.readout () t d) I) (_ : SignChange (Quadratic.value t d) J),
      Omega.And
        (Le t (I.lower.add I.lower) → Le t (J.lower.add J.lower) → Overlap I J)
        (Le (I.upper.add I.upper) t → Le (J.upper.add J.upper) t → Overlap I J)

private theorem rejected_law : ¬ arena.Law rejectedValue := fun h =>
  absurd ((h .zero (.ofInt (-1)) ⟨.ofInt 3, .ofInt 3⟩ ⟨.zero, .ofInt 2⟩ (by decide : Le _ _)
    (by decide : Le _ _) (.inl ⟨(by decide : Le zero zero), (by decide : Le zero zero)⟩)
    (.inl ⟨by decide, by decide⟩)).1 (by decide) (by decide)) (by decide)

def source : Registration arena (type_of% @quadratic_enclosures_overlap) where
  actual := actualValue
  bridge := Iff.rfl
  variation := ⟨@quadratic_enclosures_overlap, rejectedValue, rejected_law⟩
  sensitivity := sensitivity arena.Law actualValue rejectedValue rejected_law
  dependence := dependenceValue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_enclosures_overlap) (Realization sigValue) Unit Unit where
  unitName := .str ``quadratic_enclosures_overlap "audit"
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
  readout := some (realize sigValue (fun _ t d => Quadratic.value t d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PolynomialZeros
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuadraticEnclosuresOverlap

end

end Reg.D5.S3.Analysis.IntervalStreams.PolynomialZeros
