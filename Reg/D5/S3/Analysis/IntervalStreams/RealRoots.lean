import D5.S3.Analysis.IntervalStreams.RealRoots
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the root in a computed interval, of this interval, and of the size and the
degree of a polynomial. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.RealRoots

open _root_.D5.S3.Analysis.IntervalStreams.RealRoots
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.RatioPolynomial
open Omega.CoeffList (Same coeff linear rootProduct elementarySymmetric)
open Omega.FiniteRatio (Le Lt one)
open Omega.RatioInterval (Inside point)
open Omega.RatioInterval.Sequence (IsDyadic Overlap RealNumber const isDyadic_const)
open Omega.RatioInterval.Sequence.RealNumber (Equal ofRatio ring)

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

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- An interval whose endpoints are not in order. -/
private abbrev reversed : RatioInterval := ⟨.one, .zero⟩

/-- The polynomial `X`. -/
private abbrev line : List FiniteRatio := [.zero, .one]

private theorem line_ne : ¬ Same ratios line [] := fun h =>
  absurd (h 1) (by decide : ¬ FiniteRatio.Equivalent .one .zero)

private theorem line_root : IsRoot line (const .zero) :=
  ⟨isDyadic_const _, fun _ => (by decide : RatioInterval.Overlap (horner line (point .zero))
    (point .zero))⟩

/-- The constant polynomial one. -/
private abbrev unit : List FiniteRatio := [.one]

private theorem unit_ne : ¬ Same ratios unit [] := fun h =>
  absurd (h 0) (by decide : ¬ FiniteRatio.Equivalent .one .zero)

private theorem unit_total : total (multiplicity unit) (realRoots unit unit_ne) = 0 :=
  Nat.le_zero.mp (total_multiplicity unit_ne).1

private abbrev sigRoot : Signature :=
  signature (List FiniteRatio) (fun _ => RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualRoot : Realization sigRoot :=
  realize sigRoot (fun _ p I => realRoot p I) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedRoot : Realization sigRoot :=
  realize sigRoot (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceRoot : ObservationalDependence sigRoot actualRoot := by
  intro ⟨⟩
  exact ⟨line, point .zero, point .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigInterval : Signature :=
  signature (Unit) (fun _ => RatioInterval)
    (fun _ => RatioInterval)

private def actualInterval : Realization sigInterval :=
  realize sigInterval (fun _ _ I => I) (fun e => nomatch e)

/-- Every interval is replaced by the point zero. -/
private def rejectedInterval : Realization sigInterval :=
  realize sigInterval (fun _ _ _ => point .zero) (fun e => nomatch e)

private theorem dependenceInterval : ObservationalDependence sigInterval actualInterval := by
  intro ⟨⟩
  exact ⟨(), point .zero, point .one, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigSize : Signature :=
  signature (Unit) (fun _ => List FiniteRatio)
    (fun _ => Nat)

private def actualSize : Realization sigSize :=
  realize sigSize (fun _ _ p => size p) (fun e => nomatch e)

/-- Every size is replaced by zero. -/
private def rejectedSize : Realization sigSize :=
  realize sigSize (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceSize : ObservationalDependence sigSize actualSize := by
  intro ⟨⟩
  exact ⟨(), unit, line, fun h => absurd h (by decide)⟩

private abbrev sigStream : Signature :=
  signature (Unit) (fun _ => Nat → RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualStream : Realization sigStream :=
  realize sigStream (fun _ _ y => y) (fun e => nomatch e)

/-- Every interval is replaced by the point five. -/
private def rejectedStream : Realization sigStream :=
  realize sigStream (fun _ _ _ _ => point (.ofInt 5)) (fun e => nomatch e)

private theorem dependenceStream : ObservationalDependence sigStream actualStream := by
  intro ⟨⟩
  exact ⟨(), const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigNumber : Signature :=
  signature (Unit) (fun _ => Nat → RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualNumber : Realization sigNumber :=
  realize sigNumber (fun _ _ y => y) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedNumber : Realization sigNumber :=
  realize sigNumber (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceNumber : ObservationalDependence sigNumber actualNumber := by
  intro ⟨⟩
  exact ⟨(), const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigDegree : Signature :=
  signature (Unit) (fun _ => List FiniteRatio)
    (fun _ => Nat)

private def actualDegree : Realization sigDegree :=
  realize sigDegree (fun _ _ p => degree p) (fun e => nomatch e)

/-- Every degree is replaced by one. -/
private def rejectedDegree : Realization sigDegree :=
  realize sigDegree (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependenceDegree : ObservationalDependence sigDegree actualDegree := by
  intro ⟨⟩
  exact ⟨(), unit, line, fun h => absurd h (by decide)⟩

namespace AllRealRootsIsolated

private abbrev arena : Arena where
  signature := sigRoot
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And (Ascending (realRoots p hp))
        (Omega.And
          (∀ I, Omega.List.Mem I (realRoots p hp) → Omega.And (Lt I.lower I.upper)
            (Omega.And
              (Omega.And (IsRoot p (observed.readout () p I)) (∀ k, Inside (realRoot p I k) I))
              (∀ x, IsRoot p x → (∀ k, RatioInterval.Overlap (x k) I) →
                Overlap x (realRoot p I))))
          (∀ x, IsRoot p x → Omega.Exists (fun I =>
            Omega.And (Omega.List.Mem I (realRoots p hp))
              (Omega.And (Overlap x (realRoot p I))
                (∀ J, Omega.List.Mem J (realRoots p hp) → Overlap x (realRoot p J) →
                  Omega.Eq J I)))))

private theorem rejected_law : ¬ arena.Law rejectedRoot := fun h => by
  obtain ⟨I, member, _⟩ := (all_real_roots_isolated line_ne).2.2 _ line_root
  exact absurd (((h line_ne).2.1 I member).2.1.1.isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @all_real_roots_isolated) where
  actual := actualRoot
  bridge := Iff.rfl
  variation := ⟨@all_real_roots_isolated, rejectedRoot, rejected_law⟩
  sensitivity := sensitivity arena.Law actualRoot rejectedRoot rejected_law
  dependence := dependenceRoot

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_real_roots_isolated) (Realization sigRoot) Unit Unit where
  unitName := .str ``all_real_roots_isolated "audit"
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
  readout := some (realize sigRoot (fun _ p I => realRoot p I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllRealRootsIsolated

namespace SignChangesOfSeparablePart

private abbrev arena : Arena where
  signature := sigInterval
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And
        (Omega.And (polynomials.Divides (separablePart p) p)
          (∀ x, Omega.Iff (IsRoot (separablePart p) x) (IsRoot p x)))
        (∀ {I : RatioInterval}, Omega.List.Mem I (realRoots p hp) →
          Omega.And (Inside I (symmetric (rootBound (separablePart p))))
            (Omega.And (Lt I.lower I.upper)
              (StrictSignChange (value (separablePart p)) (observed.readout () () I))))

private theorem rejected_law : ¬ arena.Law rejectedInterval := fun h => by
  obtain ⟨I, member, _⟩ := (all_real_roots_isolated line_ne).2.2 _ line_root
  rcases ((h line_ne).2 member).2.2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact FiniteRatio.lt_iff_not_le.mp a b.left
  · exact FiniteRatio.lt_iff_not_le.mp b a.left

def source : Registration arena (type_of% @sign_changes_of_separable_part) where
  actual := actualInterval
  bridge := Iff.rfl
  variation := ⟨@sign_changes_of_separable_part, rejectedInterval, rejected_law⟩
  sensitivity := sensitivity arena.Law actualInterval rejectedInterval rejected_law
  dependence := dependenceInterval

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sign_changes_of_separable_part) (Realization sigInterval) Unit Unit where
  unitName := .str ``sign_changes_of_separable_part "audit"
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
  readout := some (realize sigInterval (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignChangesOfSeparablePart

namespace NumberOfRealRoots

private abbrev arena : Arena where
  signature := sigSize
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And
        (Omega.And
          (∀ {X : Omega.List (Omega.Nat → RatioInterval)}, IsRootList p X →
            Omega.Eq X.length (realRoots p hp).length)
          (∀ {Y : Omega.List (Omega.Nat → RatioInterval)},
            (∀ x, Omega.List.Mem x Y → IsRoot p x) →
            Omega.List.Pairwise (fun x y => Omega.Not (Overlap x y)) Y →
              Omega.Nat.le Y.length (realRoots p hp).length))
        (Omega.And (Omega.Nat.lt (realRoots p hp).length (size (separablePart p)))
          (Omega.Nat.lt (realRoots p hp).length (observed.readout () () p)))

private theorem rejected_law : ¬ arena.Law rejectedSize := fun h => Nat.not_lt_zero _ (h
  line_ne).2.2

def source : Registration arena (type_of% @number_of_real_roots) where
  actual := actualSize
  bridge := Iff.rfl
  variation := ⟨@number_of_real_roots, rejectedSize, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSize rejectedSize rejected_law
  dependence := dependenceSize

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@number_of_real_roots) (Realization sigSize) Unit Unit where
  unitName := .str ``number_of_real_roots "audit"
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
  readout := some (realize sigSize (fun _ _ p => size p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NumberOfRealRoots

namespace RootsEqualOrSeparated

private abbrev arena : Arena where
  signature := sigStream
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And (Lt FiniteRatio.zero (rootGap p hp))
        (∀ {x y : Omega.Nat → RatioInterval}, IsRoot p x → IsRoot p y →
          Omega.Or (Overlap x (observed.readout () () y))
            (Omega.Or (∀ k, Le ((x k).lower.add (rootGap p hp)) (y k).upper)
              (∀ k, Le ((y k).lower.add (rootGap p hp)) (x k).upper)))

private theorem rejected_law : ¬ arena.Law rejectedStream := fun h => by
  have apart := FiniteRatio.lt_iff_not_le.mp (FiniteRatio.lt_add_of_pos (h line_ne).1 .zero)
  rcases (h line_ne).2 line_root line_root with o | l | l
  · exact absurd (o 0) (by decide)
  · exact apart (l 0)
  · exact apart (l 0)

def source : Registration arena (type_of% @roots_equal_or_separated) where
  actual := actualStream
  bridge := Iff.rfl
  variation := ⟨@roots_equal_or_separated, rejectedStream, rejected_law⟩
  sensitivity := sensitivity arena.Law actualStream rejectedStream rejected_law
  dependence := dependenceStream

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@roots_equal_or_separated) (Realization sigStream) Unit Unit where
  unitName := .str ``roots_equal_or_separated "audit"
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
  readout := some (realize sigStream (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RootsEqualOrSeparated

namespace MultiplicitiesComputed

private abbrev arena : Arena where
  signature := sigRoot
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And
        (∀ {I : RatioInterval}, Omega.List.Mem I (realRoots p hp) →
          HasMultiplicity p (observed.readout () p I) (multiplicity p I))
        (∀ (x : RealNumber) (m : Omega.Nat),
          Omega.Iff (HasMultiplicity p x.val m.succ)
            (Omega.And
              (realPolynomials.Divides
                (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ) (toReal p))
              (Omega.Not (realPolynomials.Divides
                (realPolynomials.toCommSemiringOps.pow (linear ring x) m.succ.succ)
                (toReal p)))))

private theorem rejected_law : ¬ arena.Law rejectedRoot := fun h => by
  obtain ⟨I, member, _⟩ := (all_real_roots_isolated line_ne).2.2 _ line_root
  exact absurd (((h line_ne).1 member).isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @multiplicities_computed) where
  actual := actualRoot
  bridge := Iff.rfl
  variation := ⟨@multiplicities_computed, rejectedRoot, rejected_law⟩
  sensitivity := sensitivity arena.Law actualRoot rejectedRoot rejected_law
  dependence := dependenceRoot

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@multiplicities_computed) (Realization sigRoot) Unit Unit where
  unitName := .str ``multiplicities_computed "audit"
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
  readout := some (realize sigRoot (fun _ p I => realRoot p I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MultiplicitiesComputed

namespace FactorizationByMultiplicity

private abbrev arena : Arena where
  signature := sigNumber
  Law observed := ∀ {p : Omega.List FiniteRatio} (_ : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And
        (Same ratios p (polynomials.mul (CoeffList.C (lead p))
          (powerProduct (separableParts p) Omega.Nat.one)))
        (Omega.And
          (∀ i, Omega.And (FiniteRatio.Equivalent (lead (separableFactor p i)) one)
            (∀ d, polynomials.Divides (polynomials.mul d d) (separableFactor p i) →
              polynomials.Divides d polynomials.one))
          (Omega.And
            (∀ {i j : Omega.Nat}, Omega.Not (Omega.Eq i j) →
              polynomials.Comaximal (separableFactor p i) (separableFactor p j))
            (∀ (x : Omega.Nat → RatioInterval) (i : Omega.Nat),
              Omega.Iff (IsRoot (separableFactor p i) x) (HasMultiplicity p (observed.readout () ()
                x) i.succ))))

private theorem rejected_law : ¬ arena.Law rejectedNumber := fun h => by
  obtain ⟨i, _, root⟩ := line_root.exists_separableFactor line_ne
  exact absurd ((((h line_ne).2.2.2 _ i).mp root).isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @factorization_by_multiplicity) where
  actual := actualNumber
  bridge := Iff.rfl
  variation := ⟨@factorization_by_multiplicity, rejectedNumber, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNumber rejectedNumber rejected_law
  dependence := dependenceNumber

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@factorization_by_multiplicity) (Realization sigNumber) Unit Unit where
  unitName := .str ``factorization_by_multiplicity "audit"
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
  readout := some (realize sigNumber (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FactorizationByMultiplicity

namespace TotalMultiplicity

private abbrev arena : Arena where
  signature := sigDegree
  Law observed := ∀ {p : Omega.List FiniteRatio} (hp : Omega.Not (Same ratios p Omega.List.nil)),
      Omega.And (Omega.Nat.le (total (multiplicity p) (realRoots p hp)) (degree p))
        (Omega.Iff (Omega.Eq (total (multiplicity p) (realRoots p hp)) (observed.readout () () p))
          (Omega.Exists (fun a => Omega.Exists (fun K => realPolynomials.eqv (toReal p)
            (realPolynomials.mul (CoeffList.C a) (rootProduct ring K))))))

private theorem rejected_law : ¬ arena.Law rejectedDegree := fun h =>
  absurd (unit_total.symm.trans ((h unit_ne).2.mpr
    ((total_multiplicity unit_ne).2.mp unit_total))) (by decide)

def source : Registration arena (type_of% @total_multiplicity) where
  actual := actualDegree
  bridge := Iff.rfl
  variation := ⟨@total_multiplicity, rejectedDegree, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDegree rejectedDegree rejected_law
  dependence := dependenceDegree

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@total_multiplicity) (Realization sigDegree) Unit Unit where
  unitName := .str ``total_multiplicity "audit"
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
  readout := some (realize sigDegree (fun _ _ p => degree p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RealRoots
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TotalMultiplicity

end

end Reg.D5.S3.Analysis.IntervalStreams.RealRoots
