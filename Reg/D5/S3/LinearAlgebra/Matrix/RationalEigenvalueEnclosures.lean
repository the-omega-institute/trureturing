import D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the characteristic polynomial, its slope bound and the enclosures of the
eigenvalues. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures

open _root_.D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open Omega.RatioInterval (Mem Ordered Overlap Inside SignChange point)
open Omega.RatioInterval.Quadratic (upperRoot lowerRoot)
open Omega.RatioInterval.Sequence (IsDyadic sample shift)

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

private instance (x : FiniteRatio) (I : RatioInterval) : Decidable (RatioInterval.Mem x I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

/-- The matrix with rows `(0, 1)` and `(1, 0)`. -/
private abbrev swap : RationalMat2 := ⟨.zero, .one, .one, .zero⟩

/-- The matrix with rows `(1, 0)` and `(0, 0)`. -/
private abbrev axis : RationalMat2 := ⟨.one, .zero, .zero, .zero⟩

/-- The zero matrix. -/
private abbrev nil : RationalMat2 := ⟨.zero, .zero, .zero, .zero⟩

/-- The diagonal matrix with entries 0, 1 and 2. -/
private abbrev steps : RationalMat3 :=
  ⟨.zero, .zero, .zero, .zero, .one, .zero, .zero, .zero, .ofInt 2⟩

private theorem isolated : steps.Isolates ⟨⟨-1, 3⟩, ⟨1, 3⟩⟩ ⟨⟨3, 3⟩, ⟨5, 3⟩⟩ ⟨⟨7, 3⟩, ⟨9, 3⟩⟩ :=
  ⟨by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private abbrev sigCharacteristic : Signature :=
  signature (Unit) (fun _ => RationalMat2) (fun _ => List FiniteRatio)

private def actualCharacteristic : Realization sigCharacteristic :=
  realize sigCharacteristic (fun _ _ A => A.characteristic) (fun e => nomatch e)

/-- Every characteristic polynomial is replaced by the constant 1. -/
private def rejectedCharacteristic : Realization sigCharacteristic :=
  realize sigCharacteristic (fun _ _ _ => [.one]) (fun e => nomatch e)

private theorem dependenceCharacteristic : ObservationalDependence sigCharacteristic
  actualCharacteristic := by
  intro ⟨⟩
  exact ⟨(), nil, swap, fun h =>
    absurd (congrArg (fun p : List FiniteRatio => (p.headD .zero).num) h) (by decide)⟩

private abbrev sigSlope : Signature :=
  signature (RationalMat2) (fun _ => RatioInterval) (fun _ => FiniteRatio)

private def actualSlope : Realization sigSlope :=
  realize sigSlope (fun _ A K => RatioPolynomial.slopeBound A.characteristic K) (fun e => nomatch e)

/-- Every slope bound is replaced by zero. -/
private def rejectedSlope : Realization sigSlope :=
  realize sigSlope (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceSlope : ObservationalDependence sigSlope actualSlope := by
  intro ⟨⟩
  exact ⟨nil, ⟨.zero, .zero⟩, ⟨.one, .one⟩, fun h =>
    absurd (congrArg FiniteRatio.num h) (by decide)⟩

private abbrev sigLower : Signature :=
  signature (RationalMat2) (fun _ => Nat) (fun _ => RatioInterval)

private def actualLower : Realization sigLower :=
  realize sigLower (fun _ A k => A.lowerEigenvalue k) (fun e => nomatch e)

/-- Every enclosure is replaced by `[0, 0]`. -/
private def rejectedLower : Realization sigLower :=
  realize sigLower (fun _ _ _ => ⟨.zero, .zero⟩) (fun e => nomatch e)

private theorem dependenceLower : ObservationalDependence sigLower actualLower := by
  intro ⟨⟩
  exact ⟨swap, 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.width.denPred) h) (by decide)⟩

private abbrev sigUpper : Signature :=
  signature (RationalMat2) (fun _ => Nat) (fun _ => RatioInterval)

private def actualUpper : Realization sigUpper :=
  realize sigUpper (fun _ A m => A.upperEigenvalue m) (fun e => nomatch e)

/-- Every enclosure is replaced by `[0, 0]`. -/
private def rejectedUpper : Realization sigUpper :=
  realize sigUpper (fun _ _ _ => ⟨.zero, .zero⟩) (fun e => nomatch e)

private theorem dependenceUpper : ObservationalDependence sigUpper actualUpper := by
  intro ⟨⟩
  exact ⟨swap, 0, 2, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.lower.num) h) (by decide)⟩

private abbrev sigFalling : Signature :=
  signature (Σ _ : RationalMat3, RatioInterval) (fun _ => Nat) (fun _ => RatioInterval)

private def actualFalling : Realization sigFalling :=
  realize sigFalling (fun _ q j => q.1.fallingEigenvalue q.2 j) (fun e => nomatch e)

/-- Every enclosure is replaced by `[0, 0]`. -/
private def rejectedFalling : Realization sigFalling :=
  realize sigFalling (fun _ _ _ => ⟨.zero, .zero⟩) (fun e => nomatch e)

private theorem dependenceFalling : ObservationalDependence sigFalling actualFalling := by
  intro ⟨⟩
  exact ⟨⟨steps, ⟨⟨3, 3⟩, ⟨5, 3⟩⟩⟩, 0, 1, fun h =>
    absurd (congrArg (fun I : RatioInterval => I.upper.denPred) h) (by decide)⟩

namespace EigenvalueCriteria

private abbrev arena : Arena where
  signature := sigCharacteristic
  Law observed := ∀ (A : RationalMat2),
      Omega.And
        (∀ x, Omega.Iff (Omega.Exists (fun v => Omega.Exists (RationalMat2.IsEigenvector A x v)))
          (Equivalent (RatioPolynomial.value (observed.readout () () A) x) zero))
        (Omega.And
          (Omega.Iff (Le zero A.disc)
            (Omega.Exists (SignChange (RatioPolynomial.value A.characteristic))))
          (A.Symmetric → Le zero A.disc))

private theorem rejected_law : ¬ arena.Law rejectedCharacteristic := fun h =>
  absurd (((h nil).1 .zero).mp (((eigenvalue_criteria nil).1 .zero).mpr (by decide))) (by decide)

def source : Registration arena (type_of% @eigenvalue_criteria) where
  actual := actualCharacteristic
  bridge := Iff.rfl
  variation := ⟨@eigenvalue_criteria, rejectedCharacteristic, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCharacteristic rejectedCharacteristic rejected_law
  dependence := dependenceCharacteristic

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eigenvalue_criteria) (Realization sigCharacteristic) Unit Unit where
  unitName := .str ``eigenvalue_criteria "audit"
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
  readout := some (realize sigCharacteristic (fun _ _ A => A.characteristic) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EigenvalueCriteria

namespace EigenvalueEnclosures

private abbrev arena : Arena where
  signature := sigCharacteristic
  Law observed := ∀ {A : RationalMat2} (_ : Le zero A.disc) (k m : Omega.Nat),
      Omega.And
        (Omega.And
          (Mem zero (RatioPolynomial.horner (observed.readout () () A) (lowerRoot A.trace A.det k)))
          (Mem zero (RatioPolynomial.horner A.characteristic (upperRoot A.trace A.det m))))
        (Omega.And
          (Omega.And
            (Overlap ((lowerRoot A.trace A.det k).add (upperRoot A.trace A.det m)) (point A.trace))
            (Overlap ((lowerRoot A.trace A.det k).mul (upperRoot A.trace A.det m)) (point A.det)))
          (Omega.And
            (RatioInterval.Quadratic.Pair A.trace A.det (lowerRoot A.trace A.det k)
              (upperRoot A.trace A.det m))
            (Omega.And
              (Equivalent (lowerRoot A.trace A.det k).width
                ((one.add A.disc).half.mul (dyadic k)))
              (Equivalent (upperRoot A.trace A.det m).width
                ((one.add A.disc).half.mul (dyadic m))))))

private theorem rejected_law : ¬ arena.Law rejectedCharacteristic := fun h =>
  absurd (h (A := nil) (by decide) 0 0).1.1 (by decide)

def source : Registration arena (type_of% @eigenvalue_enclosures) where
  actual := actualCharacteristic
  bridge := Iff.rfl
  variation := ⟨@eigenvalue_enclosures, rejectedCharacteristic, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCharacteristic rejectedCharacteristic rejected_law
  dependence := dependenceCharacteristic

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eigenvalue_enclosures) (Realization sigCharacteristic) Unit Unit where
  unitName := .str ``eigenvalue_enclosures "audit"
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
  readout := some (realize sigCharacteristic (fun _ _ A => A.characteristic) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EigenvalueEnclosures

namespace ApproximateEigenvectors

private abbrev arena : Arena where
  signature := sigSlope
  Law observed := ∀ (A : RationalMat2),
      Omega.And
        (∀ {I K : RatioInterval}, Ordered I → Inside I K →
          SignChange (RatioPolynomial.value A.characteristic) I → ∀ {x : FiniteRatio}, Mem x I →
            Omega.And
              (Omega.Not (Equivalent A.b zero) →
                Omega.And
                  (Equivalent (((A.a.mul one).add (A.b.mul ((x.sub A.a).mul A.b.inv))).sub
                    (x.mul one)) zero)
                  (Le (((A.c.mul one).add (A.d.mul ((x.sub A.a).mul A.b.inv))).sub
                      (x.mul ((x.sub A.a).mul A.b.inv))).abs
                    (((observed.readout () A K).mul I.width.abs).mul
                      A.b.abs.inv)))
              (Omega.Not (Equivalent A.c zero) →
                Omega.And
                  (Equivalent (((A.d.mul one).add (A.c.mul ((x.sub A.d).mul A.c.inv))).sub
                    (x.mul one)) zero)
                  (Le (((A.b.mul one).add (A.a.mul ((x.sub A.d).mul A.c.inv))).sub
                      (x.mul ((x.sub A.d).mul A.c.inv))).abs
                    (((RatioPolynomial.slopeBound A.exchanged.characteristic K).mul
                      I.width.abs).mul A.c.abs.inv))))
        (Equivalent A.b zero → Equivalent A.c zero →
          Omega.And (RationalMat2.IsEigenvector A A.a one zero)
            (RationalMat2.IsEigenvector A A.d zero one))

private theorem rejected_law : ¬ arena.Law rejectedSlope := fun h =>
  absurd (((h swap).1 (I := ⟨.zero, .ofInt 2⟩) (K := ⟨.zero, .ofInt 2⟩) (by decide) (by decide)
    (.inl ⟨by decide, by decide⟩) (x := .zero) (by decide)).1 (by decide)).2 (by decide)

def source : Registration arena (type_of% @approximate_eigenvectors) where
  actual := actualSlope
  bridge := Iff.rfl
  variation := ⟨@approximate_eigenvectors, rejectedSlope, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSlope rejectedSlope rejected_law
  dependence := dependenceSlope

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@approximate_eigenvectors) (Realization sigSlope) Unit Unit where
  unitName := .str ``approximate_eigenvectors "audit"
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
  readout := some (realize sigSlope (fun _ A K => RatioPolynomial.slopeBound A.characteristic K)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ApproximateEigenvectors

namespace SymmetricEigenvalueEnclosures

private abbrev arena : Arena where
  signature := sigLower
  Law observed := ∀ {A : RationalMat2} (_ : A.Symmetric),
      Omega.And
        (∀ k m, Omega.And
          (RatioInterval.Quadratic.Pair A.trace A.det (A.lowerEigenvalue k) (A.upperEigenvalue m))
          (Omega.And
            (Overlap ((A.lowerEigenvalue k).add (A.upperEigenvalue m)) (point A.trace))
            (Overlap ((A.lowerEigenvalue k).mul (A.upperEigenvalue m)) (point A.det))))
        (Omega.And
          (∀ k, Omega.And (Equivalent (observed.readout () A k).width (A.b.abs.mul (dyadic k)))
            (Equivalent (A.upperEigenvalue k).width (A.b.abs.mul (dyadic k))))
          (Omega.And
            (∀ s, Le A.b.abs (twoPow s) →
              Omega.And (IsDyadic (sample (shift s) A.lowerEigenvalue))
                (IsDyadic (sample (shift s) A.upperEigenvalue)))
            (∀ k m, Omega.And (Overlap (A.lowerEigenvalue k) (lowerRoot A.trace A.det m))
              (Overlap (A.upperEigenvalue k) (upperRoot A.trace A.det m)))))

private theorem rejected_law : ¬ arena.Law rejectedLower := fun h =>
  absurd ((h (A := swap) (by decide : Equivalent _ _)).2.1 0).1 (by decide)

def source : Registration arena (type_of% @symmetric_eigenvalue_enclosures) where
  actual := actualLower
  bridge := Iff.rfl
  variation := ⟨@symmetric_eigenvalue_enclosures, rejectedLower, rejected_law⟩
  sensitivity := sensitivity arena.Law actualLower rejectedLower rejected_law
  dependence := dependenceLower

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symmetric_eigenvalue_enclosures) (Realization sigLower) Unit Unit where
  unitName := .str ``symmetric_eigenvalue_enclosures "audit"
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
  readout := some (realize sigLower (fun _ A k => A.lowerEigenvalue k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SymmetricEigenvalueEnclosures

namespace SymmetricEigenvalueGap

private abbrev arena : Arena where
  signature := sigUpper
  Law observed := ∀ {A : RationalMat2} (_ : A.Symmetric),
      Omega.And
        (∀ {k m}, Omega.Nat.le Omega.Nat.one k → Omega.Nat.le Omega.Nat.one m →
          Le (FiniteRatio.max (A.a.sub A.d).abs A.b.abs)
            ((observed.readout () A m).lower.sub (A.lowerEigenvalue k).upper))
        (Omega.Iff (Omega.Not (Equivalent A.disc zero))
          (∀ k m, Omega.Nat.le Omega.Nat.one k → Omega.Nat.le Omega.Nat.one m →
            Lt (A.lowerEigenvalue k).upper (A.upperEigenvalue m).lower))

private theorem rejected_law : ¬ arena.Law rejectedUpper := fun h =>
  absurd ((h (A := axis) (by decide : Equivalent _ _)).1 (k := 1) (m := 1) (Nat.le_refl 1)
    (Nat.le_refl 1)) (by decide)

def source : Registration arena (type_of% @symmetric_eigenvalue_gap) where
  actual := actualUpper
  bridge := Iff.rfl
  variation := ⟨@symmetric_eigenvalue_gap, rejectedUpper, rejected_law⟩
  sensitivity := sensitivity arena.Law actualUpper rejectedUpper rejected_law
  dependence := dependenceUpper

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symmetric_eigenvalue_gap) (Realization sigUpper) Unit Unit where
  unitName := .str ``symmetric_eigenvalue_gap "audit"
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
  readout := some (realize sigUpper (fun _ A m => A.upperEigenvalue m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "body", "arg", "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SymmetricEigenvalueGap

namespace ThreeIsolatedEigenvalues

private abbrev arena : Arena where
  signature := sigFalling
  Law observed := ∀ {A : RationalMat3} {I J K : RatioInterval} (_ : A.Isolates I J K),
      Omega.And
        (∀ i j k, Omega.And
          (A.Isolates (A.risingEigenvalue I i) (A.fallingEigenvalue J j) (A.risingEigenvalue K k))
          (Omega.And
            (Omega.And
              (Overlap (((A.risingEigenvalue I i).add (observed.readout () ⟨A, J⟩ j)).add
                (A.risingEigenvalue K k)) (point A.trace))
              (Overlap (((A.risingEigenvalue I i).mul (A.fallingEigenvalue J j)).mul
                (A.risingEigenvalue K k)) (point A.det)))
            (Overlap
              ((((A.risingEigenvalue I i).mul (A.fallingEigenvalue J j)).add
                ((A.risingEigenvalue I i).mul (A.risingEigenvalue K k))).add
                ((A.fallingEigenvalue J j).mul (A.risingEigenvalue K k))) (point A.minors))))
        (∀ s, Le I.width (twoPow s) → Le J.width (twoPow s) → Le K.width (twoPow s) →
          Omega.And (IsDyadic (sample (shift s) (A.risingEigenvalue I)))
            (Omega.And (IsDyadic (sample (shift s) (A.fallingEigenvalue J)))
              (IsDyadic (sample (shift s) (A.risingEigenvalue K)))))

private theorem rejected_law : ¬ arena.Law rejectedFalling := fun h =>
  absurd ((h isolated).1 0 0 0).2.1.1 (by decide)

def source : Registration arena (type_of% @three_isolated_eigenvalues) where
  actual := actualFalling
  bridge := Iff.rfl
  variation := ⟨@three_isolated_eigenvalues, rejectedFalling, rejected_law⟩
  sensitivity := sensitivity arena.Law actualFalling rejectedFalling rejected_law
  dependence := dependenceFalling

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_isolated_eigenvalues) (Realization sigFalling) Unit Unit where
  unitName := .str ``three_isolated_eigenvalues "audit"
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
  readout := some (realize sigFalling (fun _ q j => q.1.fallingEigenvalue q.2 j) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeIsolatedEigenvalues

end

end Reg.D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
