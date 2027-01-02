import D5.S3.Analysis.IntervalIntegral.SquareRoots
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a sequence of intervals, of an endpoint of an integral and of the squares of
rational numbers. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalIntegral.SquareRoots

open _root_.D5.S3.Analysis.IntervalIntegral.SquareRoots
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Integral Omega.SquareRoot
open Omega.FiniteRatio (Le Lt Equivalent zero natDiv)
open Omega.RatioInterval (Inside Ordered point)
open Omega.RatioInterval.Sequence (Convergent IsDyadic const convergent_const)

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

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- The interval `[0, 1]`. -/
private abbrev unit : RatioInterval := ⟨.zero, .one⟩

private theorem unit_lower : Le zero unit.lower := by decide

private abbrev sigInterval : Signature :=
  signature (Nat → RatioInterval) (fun _ => Nat)
    (fun _ => RatioInterval)

private def actualInterval : Realization sigInterval :=
  realize sigInterval (fun _ J n => J n) (fun e => nomatch e)

/-- Every interval is replaced by the point minus one. -/
private def rejectedInterval : Realization sigInterval :=
  realize sigInterval (fun _ _ _ => point FiniteRatio.one.neg) (fun e => nomatch e)

private theorem dependenceInterval : ObservationalDependence sigInterval actualInterval := by
  intro ⟨⟩
  exact ⟨fun n => point (.ofInt n), 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigEndpoint : Signature :=
  signature (Unit) (fun _ => FiniteRatio)
    (fun _ => FiniteRatio)

private def actualEndpoint : Realization sigEndpoint :=
  realize sigEndpoint (fun _ _ b => b) (fun e => nomatch e)

/-- Every upper endpoint is replaced by zero. -/
private def rejectedEndpoint : Realization sigEndpoint :=
  realize sigEndpoint (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceEndpoint : ObservationalDependence sigEndpoint actualEndpoint := by
  intro ⟨⟩
  exact ⟨(), .zero, .one, fun h =>
    absurd (congrArg (fun x : FiniteRatio => x.num) h) (by decide)⟩

private abbrev sigSquare : Signature :=
  signature (Unit) (fun _ => FiniteRatio)
    (fun _ => FiniteRatio)

private def actualSquare : Realization sigSquare :=
  realize sigSquare (fun _ _ r => r.mul r) (fun e => nomatch e)

/-- Every square is replaced by minus one. -/
private def rejectedSquare : Realization sigSquare :=
  realize sigSquare (fun _ _ _ => FiniteRatio.one.neg) (fun e => nomatch e)

private theorem dependenceSquare : ObservationalDependence sigSquare actualSquare := by
  intro ⟨⟩
  exact ⟨(), .zero, .one, fun h =>
    absurd (congrArg (fun x : FiniteRatio => x.num) h) (by decide)⟩

namespace SquareRootIff

private abbrev arena : Arena where
  signature := sigInterval
  Law observed := ∀ {D : RatioInterval} (h : Le zero D.lower) {x J : Omega.Nat → RatioInterval}
      (_ : Convergent x) (_ : ∀ n, Inside (x n) D) (_ : Convergent J),
      Omega.Iff (RatioInterval.Sequence.Overlap J ((sqrt D h).along x))
        (Omega.And (RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul J J) x)
          (∀ n, Le zero (observed.readout () J n).upper))

private theorem rejected_law : ¬ arena.Law rejectedInterval := fun h =>
  have inside : ∀ n, Inside (const .zero n) unit := fun _ => (by decide : Inside (point .zero) unit)
  have root := (sqrt unit unit_lower).convergent_along (convergent_const .zero) inside
  absurd (((h unit_lower (convergent_const .zero) inside root).mp
    (RatioInterval.Sequence.overlap_self_iff.mpr root.ordered)).2 0) (by decide)

def source : Registration arena (type_of% @square_root_iff) where
  actual := actualInterval
  bridge := Iff.rfl
  variation := ⟨@square_root_iff, rejectedInterval, rejected_law⟩
  sensitivity := sensitivity arena.Law actualInterval rejectedInterval rejected_law
  dependence := dependenceInterval

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@square_root_iff) (Realization sigInterval) Unit Unit where
  unitName := .str ``square_root_iff "audit"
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
  readout := some (realize sigInterval (fun _ J n => J n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.SquareRoots
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareRootIff

namespace SquareRootIntegral

private abbrev arena : Arena where
  signature := sigEndpoint
  Law observed := ∀ {D : RatioInterval} (h : Le zero D.lower),
      Omega.And ((sqrt D h).Primitive (sqrtPrimitive D h).value D)
        (Omega.And
          (∀ {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
            RatioInterval.Sequence.Overlap ((sqrt D h).integral a (observed.readout () () b))
              ((sqrtPrimitive D h).difference b a))
          (Ordered D → ∀ {x y : Omega.Nat → RatioInterval}, IsDyadic x → IsDyadic y →
            RatioInterval.Sequence.Overlap ((sqrt D h).integralBetween x y)
              ((sqrtPrimitive D h).differenceBetween y x)))

private theorem rejected_law : ¬ arena.Law rejectedEndpoint := fun h =>
  absurd ((h unit_lower).2.1 (by decide : Le .zero .one) (by decide) 0) (by decide)

def source : Registration arena (type_of% @square_root_integral) where
  actual := actualEndpoint
  bridge := Iff.rfl
  variation := ⟨@square_root_integral, rejectedEndpoint, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEndpoint rejectedEndpoint rejected_law
  dependence := dependenceEndpoint

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@square_root_integral) (Realization sigEndpoint) Unit Unit where
  unitName := .str ``square_root_integral "audit"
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
  readout := some (realize sigEndpoint (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.SquareRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareRootIntegral

namespace ExistsRationalWithoutSquareRoot

private abbrev arena : Arena where
  signature := sigEndpoint
  Law observed := ∀ {a b : FiniteRatio} (_ : Lt a b),
      Omega.Exists (fun x : FiniteRatio => Omega.And (Omega.And (Lt a x) (Lt x (observed.readout ()
        () b)))
        (Omega.And (∀ s : FiniteRatio, Omega.Not (Equivalent (s.mul s) x))
          (∀ {D : RatioInterval}, Inside (point x) D → ∀ F : Extension D,
            Omega.Not (RatioInterval.Overlap
              ((F.map.toFun (point x)).mul (F.map.toFun (point x))) (point x)))))

private theorem rejected_law : ¬ arena.Law rejectedEndpoint := fun h => by
  obtain ⟨_, ⟨above, below⟩, _⟩ := h (a := .zero) (b := .one)
    (FiniteRatio.lt_iff_not_le.mpr (by decide))
  exact FiniteRatio.lt_iff_not_le.mp above below.left

def source : Registration arena (type_of% @exists_rational_without_square_root) where
  actual := actualEndpoint
  bridge := Iff.rfl
  variation := ⟨@exists_rational_without_square_root, rejectedEndpoint, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEndpoint rejectedEndpoint rejected_law
  dependence := dependenceEndpoint

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_rational_without_square_root) (Realization sigEndpoint) Unit Unit where
  unitName := .str ``exists_rational_without_square_root "audit"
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
  readout := some (realize sigEndpoint (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.SquareRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExistsRationalWithoutSquareRoot

namespace SquareRootHasIntervalExtensionIff

private abbrev arena : Arena where
  signature := sigSquare
  Law observed := ∀ {D : RatioInterval} (h : Le zero D.lower) (_ : Ordered D),
      Omega.Iff
        (Omega.Exists (fun G : Extension D => ∀ x, Inside (point x) D →
          RatioInterval.Sequence.Overlap ((sqrt D h).value x)
            ((StreamExtension.ofExtension G).value x)))
        (Omega.And (Equivalent D.lower D.upper)
          (Omega.Exists (fun r : FiniteRatio => Equivalent (observed.readout () () r) D.lower)))

private theorem rejected_law : ¬ arena.Law rejectedSquare := fun h => by
  obtain ⟨_, r, square⟩ := (h (D := point .zero) (by decide) (by decide)).mp
    ((square_root_has_interval_extension_iff (D := point .zero) (by decide) (by decide)).mpr
      ⟨by decide, .zero, by decide⟩)
  exact absurd square (by decide : ¬ Equivalent FiniteRatio.one.neg .zero)

def source : Registration arena (type_of% @square_root_has_interval_extension_iff) where
  actual := actualSquare
  bridge := Iff.rfl
  variation := ⟨@square_root_has_interval_extension_iff, rejectedSquare, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSquare rejectedSquare rejected_law
  dependence := dependenceSquare

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@square_root_has_interval_extension_iff) (Realization sigSquare) Unit Unit where
  unitName := .str ``square_root_has_interval_extension_iff "audit"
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
  readout := some (realize sigSquare (fun _ _ r => r.mul r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalIntegral.SquareRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareRootHasIntervalExtensionIff

end

end Reg.D5.S3.Analysis.IntervalIntegral.SquareRoots
