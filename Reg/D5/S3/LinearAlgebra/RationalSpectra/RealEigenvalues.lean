import D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the characteristic polynomial, of the eigenvalue in a computed interval, of a
real number, of the determinant and of an isolating interval. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues

open _root_.D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.RationalMatrix Omega.RatioPolynomial
open Omega.CoeffList (coeff)
open Omega.Determinant (IsEigenvector charpoly det matrixPower removedSum residual)
open Omega.FiniteRatio (Le Lt one zero)
open Omega.RatioInterval (Inside Mem point)
open Omega.RatioInterval.Cubic (Triple monic)
open Omega.RatioInterval.Sequence (IsDyadic Overlap const isDyadic_const)
open Omega.RatioInterval.Sequence.RealNumber (Equal ofRatio ring ringLaws)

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

private instance (x y : FiniteRatio) : Decidable (rationalRing.eqv x y) :=
  inferInstanceAs (Decidable (FiniteRatio.Equivalent x y))

/-- An interval whose endpoints are not in order. -/
private abbrev reversed : RatioInterval := ⟨.one, .zero⟩

private abbrev null : Nat → Nat → FiniteRatio := fun _ _ => .zero

/-- Zero is an eigenvalue of the zero matrix of size one. -/
private theorem null_eigenvalue : IsEigenvalue 1 null (const .zero) :=
  (isEigenvalue_const_iff 1 null .zero).mpr ⟨fun _ => .one,
    ⟨⟨0, Nat.le_refl 1, (by decide : ¬ rationalRing.eqv .one .zero)⟩, fun _ _ =>
      (by decide : rationalRing.eqv (RangeMatrix.dot rationalRing 1 (fun _ => .zero) fun _ => .one)
        (rationalRing.mul .zero .one))⟩⟩

private abbrev sigOfMatrix : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Nat) (fun p => Nat
    → Nat → p.1)
    (fun p => List p.1)

private def actualOfMatrix : Realization sigOfMatrix :=
  realize sigOfMatrix (fun _ q m => charpoly q.2.2.1 q.2.2.2 m) (fun e => nomatch e)

/-- Every characteristic polynomial is replaced by the constant polynomial one. -/
private def rejectedOfMatrix : Realization sigOfMatrix :=
  realize sigOfMatrix (fun _ q _ => [q.2.2.1.one]) (fun e => nomatch e)

private theorem dependenceOfMatrix : ObservationalDependence sigOfMatrix actualOfMatrix := by
  intro ⟨⟩
  exact ⟨⟨FiniteRatio, _, rationalRing, 1⟩, null, fun _ _ => .one, fun h =>
    absurd (congrArg (fun p : List FiniteRatio => (coeff ratios p 0).num) h) (by decide)⟩

private abbrev sigEigenvalue : Signature :=
  signature (Σ _ : Nat, Nat → Nat → FiniteRatio) (fun _ => RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualEigenvalue : Realization sigEigenvalue :=
  realize sigEigenvalue (fun _ q I => eigenvalueIn q.1 q.2 I) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedEigenvalue : Realization sigEigenvalue :=
  realize sigEigenvalue (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceEigenvalue : ObservationalDependence sigEigenvalue actualEigenvalue := by
  intro ⟨⟩
  exact ⟨⟨1, null⟩, point .zero, point .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigNumber : Signature :=
  signature (Unit) (fun _ => Nat → RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualNumber : Realization sigNumber :=
  realize sigNumber (fun _ _ x => x) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedNumber : Realization sigNumber :=
  realize sigNumber (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceNumber : ObservationalDependence sigNumber actualNumber := by
  intro ⟨⟩
  exact ⟨(), const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).upper.num) h) (by decide)⟩

private abbrev sigDeterminant : Signature :=
  signature (Nat → Nat → FiniteRatio) (fun _ => Nat)
    (fun _ => FiniteRatio)

private def actualDeterminant : Realization sigDeterminant :=
  realize sigDeterminant (fun _ m n => det rationalRing n m) (fun e => nomatch e)

/-- Every determinant is replaced by zero. -/
private def rejectedDeterminant : Realization sigDeterminant :=
  realize sigDeterminant (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceDeterminant : ObservationalDependence sigDeterminant actualDeterminant :=
  by
  intro ⟨⟩
  exact ⟨null, 0, 1, fun h =>
    absurd (congrArg (fun x : FiniteRatio => x.num) h) (by decide)⟩

private abbrev sigInterval : Signature :=
  signature (Unit) (fun _ => RatioInterval)
    (fun _ => RatioInterval)

private def actualInterval : Realization sigInterval :=
  realize sigInterval (fun _ _ I => I) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedInterval : Realization sigInterval :=
  realize sigInterval (fun _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceInterval : ObservationalDependence sigInterval actualInterval := by
  intro ⟨⟩
  exact ⟨(), point .zero, point .one, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

namespace CayleyHamilton

private abbrev arena : Arena where
  signature := sigOfMatrix
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (_ : r.Laws)
      (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → A) {i j : Omega.Nat} (_ : Omega.Nat.lt i n)
      (_ : Omega.Nat.lt j n),
      r.eqv (r.toCommSemiringOps.sum (fun k => r.mul
        (coeff r.toCommSemiringOps (observed.readout () ⟨A, relation, r, n⟩ m) k) (matrixPower r n m
          k i j)) n.succ) r.zero

private theorem rejected_law : ¬ arena.Law rejectedOfMatrix := fun h =>
  absurd (h rationalRingLaws 1 null (Nat.le_refl 1) (Nat.le_refl 1)) (by decide)

def source : Registration arena (type_of% @cayley_hamilton) where
  actual := actualOfMatrix
  bridge := Iff.rfl
  variation := ⟨@cayley_hamilton, rejectedOfMatrix, rejected_law⟩
  sensitivity := sensitivity arena.Law actualOfMatrix rejectedOfMatrix rejected_law
  dependence := dependenceOfMatrix

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_hamilton) (Realization sigOfMatrix) Unit Unit where
  unitName := .str ``cayley_hamilton "audit"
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
  readout := some (realize sigOfMatrix (fun _ q m => charpoly q.2.2.1 q.2.2.2 m) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CayleyHamilton

namespace AllRealEigenvaluesIsolated

private abbrev arena : Arena where
  signature := sigEigenvalue
  Law observed := ∀ (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → FiniteRatio),
      Omega.And (Omega.Nat.le (eigenvalueIntervals n m).length n)
        (Omega.And (Ascending (eigenvalueIntervals n m))
          (Omega.And
            (∀ I, Omega.List.Mem I (eigenvalueIntervals n m) →
              Omega.And (Omega.And (Lt I.lower I.upper)
                  (StrictSignChange (value (separablePart (charpoly rationalRing n m))) I))
                (Omega.And (Omega.And (IsEigenvalue n m (observed.readout () ⟨n, m⟩ I))
                    (∀ k, Inside (eigenvalueIn n m I k) I))
                  (∀ x, IsEigenvalue n m x → (∀ k, RatioInterval.Overlap (x k) I) →
                    Overlap x (eigenvalueIn n m I))))
            (∀ x, IsEigenvalue n m x → Omega.Exists (fun I =>
              Omega.And (Omega.List.Mem I (eigenvalueIntervals n m))
                (Omega.And (Overlap x (eigenvalueIn n m I))
                  (∀ J, Omega.List.Mem J (eigenvalueIntervals n m) →
                    Overlap x (eigenvalueIn n m J) → Omega.Eq J I))))))

private theorem rejected_law : ¬ arena.Law rejectedEigenvalue := fun h => by
  obtain ⟨I, member, _⟩ := (all_real_eigenvalues_isolated 1 null).2.2.2 _ null_eigenvalue
  exact absurd (((h 1 null).2.2.1 I member).2.1.1.isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @all_real_eigenvalues_isolated) where
  actual := actualEigenvalue
  bridge := Iff.rfl
  variation := ⟨@all_real_eigenvalues_isolated, rejectedEigenvalue, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEigenvalue rejectedEigenvalue rejected_law
  dependence := dependenceEigenvalue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_real_eigenvalues_isolated) (Realization sigEigenvalue) Unit Unit where
  unitName := .str ``all_real_eigenvalues_isolated "audit"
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
  readout := some (realize sigEigenvalue (fun _ q I => eigenvalueIn q.1 q.2 I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn",
        "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AllRealEigenvaluesIsolated

namespace EigenvalueIffEigenvector

private abbrev arena : Arena where
  signature := sigNumber
  Law observed := ∀ (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → FiniteRatio)
      {x : Omega.Nat → RatioInterval} (_ : IsDyadic x),
      Omega.And
        (Omega.Iff (IsEigenvalue n m (observed.readout () () x)) (Omega.Exists (IsRealEigenvector n
          m x)))
        (∀ {y : FiniteRatio}, Overlap x (fun _ => point y) →
          Omega.Iff (IsEigenvalue n m x) (Omega.Exists (IsEigenvector rationalRing n m y)))

private theorem rejected_law : ¬ arena.Law rejectedNumber := fun h =>
  absurd (((h 1 null (isDyadic_const _)).1.mpr ((eigenvalue_iff_eigenvector 1 null
    (isDyadic_const _)).1.mp null_eigenvalue)).isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @eigenvalue_iff_eigenvector) where
  actual := actualNumber
  bridge := Iff.rfl
  variation := ⟨@eigenvalue_iff_eigenvector, rejectedNumber, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNumber rejectedNumber rejected_law
  dependence := dependenceNumber

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eigenvalue_iff_eigenvector) (Realization sigNumber) Unit Unit where
  unitName := .str ``eigenvalue_iff_eigenvector "audit"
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
  readout := some (realize sigNumber (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EigenvalueIffEigenvector

namespace EigenvalueIffApproximateEigenvectors

private abbrev arena : Arena where
  signature := sigNumber
  Law observed := ∀ (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → FiniteRatio)
      {x : Omega.Nat → RatioInterval} (_ : IsDyadic x),
      Omega.Iff (IsEigenvalue n m (observed.readout () () x))
        (∀ ε, Lt zero ε → ∀ k, Omega.Exists (fun y => Omega.And (Mem y (x k))
          (Omega.Exists (fun w : Omega.Nat → FiniteRatio =>
            Omega.And (Omega.Exists (fun j => Omega.And (Omega.Nat.lt j n) (Le one (w j).abs)))
              (∀ i, Omega.Nat.lt i n → Le (residual rationalRing n m y w i).abs ε)))))

private theorem rejected_law : ¬ arena.Law rejectedNumber := fun h =>
  absurd (((h 1 null (isDyadic_const _)).mpr ((eigenvalue_iff_approximate_eigenvectors 1 null
    (isDyadic_const _)).mp null_eigenvalue)).isDyadic.ordered 0)
    (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @eigenvalue_iff_approximate_eigenvectors) where
  actual := actualNumber
  bridge := Iff.rfl
  variation := ⟨@eigenvalue_iff_approximate_eigenvectors, rejectedNumber, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNumber rejectedNumber rejected_law
  dependence := dependenceNumber

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eigenvalue_iff_approximate_eigenvectors) (Realization sigNumber) Unit Unit where
  unitName := .str ``eigenvalue_iff_approximate_eigenvectors "audit"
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
  readout := some (realize sigNumber (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EigenvalueIffApproximateEigenvectors

namespace TraceAndDeterminant

private abbrev arena : Arena where
  signature := sigDeterminant
  Law observed := ∀ (m : Omega.Nat → Omega.Nat → FiniteRatio),
      Omega.And
        (∀ n : Omega.Nat,
          Omega.Eq (total (multiplicity (charpoly rationalRing n.succ m))
            (realRoots (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m))) n.succ →
          Equal (CoeffList.weightedSum ring
              (rootsWithMultiplicity (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m)))
            (ofRatio (RangeMatrix.trace rationalRing n.succ m)))
        (∀ n : Omega.Nat,
          Omega.Eq (total (multiplicity (charpoly rationalRing n m))
            (realRoots (charpoly rationalRing n m) (charpoly_ne_zero n m))) n →
          Equal (CoeffList.memberProduct ring
              (repeatedRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)))
            (ofRatio (observed.readout () m n)))

private theorem rejected_law : ¬ arena.Law rejectedDeterminant := fun h =>
  have all := Nat.le_zero.mp (Nat.le_trans (total_multiplicity_le_degree (charpoly_ne_zero 0 null))
    (Nat.le_of_eq (degree_charpoly 0 null)))
  absurd (ringLaws.trans (ringLaws.symm ((h null).2 0 all)) ((trace_and_determinant null).2 0 all)
    0)
    (by decide : ¬ RatioInterval.Overlap (point .zero) (point .one))

def source : Registration arena (type_of% @trace_and_determinant) where
  actual := actualDeterminant
  bridge := Iff.rfl
  variation := ⟨@trace_and_determinant, rejectedDeterminant, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDeterminant rejectedDeterminant rejected_law
  dependence := dependenceDeterminant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trace_and_determinant) (Realization sigDeterminant) Unit Unit where
  unitName := .str ``trace_and_determinant "audit"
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
  readout := some (realize sigDeterminant (fun _ m n => det rationalRing n m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceAndDeterminant

namespace ThreeIsolatingIntervalsFound

private abbrev arena : Arena where
  signature := sigInterval
  Law observed :=
      Omega.And
        (∀ {t e d : FiniteRatio},
          Omega.Iff
            (Omega.Eq (realRoots (monic t e d) (monic_ne_zero t e d)).length
              Omega.Nat.zero.succ.succ.succ)
            (Omega.Exists (fun I => Omega.Exists (fun J => Omega.Exists (Triple t e d
              (observed.readout () () I) J)))))
        (∀ {A : RationalMat3} {I J K : RatioInterval},
          Omega.Eq (realRoots A.characteristic (monic_ne_zero A.trace A.minors A.det))
            (Omega.List.cons I (Omega.List.cons J (Omega.List.cons K Omega.List.nil))) →
          A.Isolates I J K)

private theorem rejected_law : ¬ arena.Law rejectedInterval := fun h => by
  obtain ⟨_, _, _, isolated⟩ := h.1.mp ((three_isolating_intervals_found.1 (t := .zero)
    (e := one.neg) (d := .zero)).mpr ⟨⟨.ofInt (-2), ⟨-3, 3⟩⟩, ⟨one.half.neg, one.half⟩,
      ⟨⟨3, 3⟩, .ofInt 2⟩, by decide, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩)
  exact absurd isolated.orderedFirst (by decide : ¬ RatioInterval.Ordered reversed)

def source : Registration arena (type_of% @three_isolating_intervals_found) where
  actual := actualInterval
  bridge := Iff.rfl
  variation := ⟨@three_isolating_intervals_found, rejectedInterval, rejected_law⟩
  sensitivity := sensitivity arena.Law actualInterval rejectedInterval rejected_law
  dependence := dependenceInterval

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_isolating_intervals_found) (Realization sigInterval) Unit Unit where
  unitName := .str ``three_isolating_intervals_found "audit"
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
    owner := `D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "arg", "arg", "body", "arg", "body", "arg",
        "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeIsolatingIntervalsFound

end

end Reg.D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
