import D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the determinant, of the determinant of a weighted sum of products, of a weighted
sum and of the bordered determinant. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants

open _root_.D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.Determinant

noncomputable section

/-- The sequence that is 0 at the first index and 1 afterwards. -/
private def edge : Nat → Int
  | 0 => 0
  | _ + 1 => 1

private abbrev sigDeterminant : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Nat)
    (fun p => Nat → Nat → p.1) (fun p => p.1)

private def actualDeterminant : Realization sigDeterminant :=
  realize sigDeterminant (fun _ q u => det q.2.2.1 q.2.2.2 u) (fun e => nomatch e)

/-- Every determinant is replaced by zero. -/
private def rejectedDeterminant : Realization sigDeterminant :=
  realize sigDeterminant (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceDeterminant : ObservationalDependence sigDeterminant actualDeterminant :=
  by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, 1⟩, fun _ _ => (0 : Int), fun _ _ => (1 : Int), fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigGram : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : Nat, Σ _ :
    Nat → Nat → A,
    Nat → Nat → A)
    (fun p => Nat → p.1) (fun p => p.1)

private def actualGram : Realization sigGram :=
  realize sigGram (fun _ q w =>
    det q.2.2.1 q.2.2.2.1 (fun i k => sumFrom q.2.2.1 q.2.2.2.1 0 (fun j =>
      q.2.2.1.mul (q.2.2.1.mul (q.2.2.2.2.1 i j) (w j)) (q.2.2.2.2.2 k j)))) (fun e => nomatch e)

/-- Every determinant of a weighted sum of products is replaced by zero. -/
private def rejectedGram : Realization sigGram :=
  realize sigGram (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceGram : ObservationalDependence sigGram actualGram := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, 1, fun _ _ => (1 : Int), fun _ _ => (1 : Int)⟩, fun _ => (0
    : Int), fun _ => (1 : Int), fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigSum : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : Nat, Nat →
    A)
    (fun p => Nat → p.1) (fun p => p.1)

private def actualSum : Realization sigSum :=
  realize sigSum (fun _ q u =>
    sumFrom q.2.2.1 q.2.2.2.1 0 (fun j => q.2.2.1.mul (u j) (q.2.2.2.2 j))) (fun e => nomatch e)

/-- Every weighted sum is replaced by zero. -/
private def rejectedSum : Realization sigSum :=
  realize sigSum (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceSum : ObservationalDependence sigSum actualSum := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, 1, fun _ => (1 : Int)⟩, fun _ => (0 : Int), fun _ => (1 :
    Int), fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigBordered : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : Nat, Σ _ :
    Nat → A,
    Nat → Nat → A)
    (fun p => Nat → Nat → p.1) (fun p => p.1)

private def actualBordered : Realization sigBordered :=
  realize sigBordered (fun _ q v =>
    det q.2.2.1 q.2.2.2.1.succ (fun i k => sumFrom q.2.2.1 q.2.2.2.1.succ 0 (fun j =>
      q.2.2.1.mul (q.2.2.1.mul (bordered q.2.2.1 q.2.2.2.2.2 i j) (q.2.2.2.2.1 j))
        (bordered q.2.2.1 v k j)))) (fun e => nomatch e)

/-- Every bordered determinant is replaced by zero. -/
private def rejectedBordered : Realization sigBordered :=
  realize sigBordered (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceBordered : ObservationalDependence sigBordered actualBordered := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, 1, fun _ => (1 : Int), fun _ => edge⟩,
    fun _ _ => (0 : Int), fun _ => edge, fun h =>
      absurd (show (0 : Int) = 1 from h) (by decide)⟩

namespace QuotientMatrixDeterminant

private abbrev arena : Arena where
  signature := sigDeterminant
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (n : Omega.Nat) (x y : Omega.Nat → A) (u : Omega.Nat → Omega.Nat → A)
      (_ : ∀ i j, r.eqv (r.mul (u i j) (r.add (x i) (y j))) r.one),
      r.eqv (r.mul (observed.readout () ⟨A, relation, r, n⟩ u) (grid r n n 0 0 (fun i j => r.add (x
        i) (y j))))
        (r.mul (differences r n 0 x) (differences r n 0 y))

private theorem rejected_law : ¬ arena.Law rejectedDeterminant := fun h =>
  absurd (show (0 : Int) = 1 from h intRing intRingLaws 1 (fun _ => (1 : Int)) (fun _ => (0 : Int))
    (fun _ _ => (1 : Int)) (fun _ _ => rfl)) (by decide)

def source : Registration arena (type_of% @quotient_matrix_determinant) where
  actual := actualDeterminant
  bridge := Iff.rfl
  variation := ⟨@quotient_matrix_determinant, rejectedDeterminant, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDeterminant rejectedDeterminant rejected_law
  dependence := dependenceDeterminant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quotient_matrix_determinant) (Realization sigDeterminant) Unit Unit where
  unitName := .str ``quotient_matrix_determinant "audit"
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
  readout := some (realize sigDeterminant (fun _ q u => det q.2.2.1 q.2.2.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuotientMatrixDeterminant

namespace WeightedGramDeterminant

private abbrev arena : Arena where
  signature := sigGram
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (n : Omega.Nat) (b b' : Omega.Nat → Omega.Nat → A) (w : Omega.Nat → A),
      Omega.And
        (r.eqv
          (observed.readout () ⟨A, relation, r, n, b, b'⟩ w)
          (r.mul (r.mul (productFrom r n 0 w) (det r n b)) (det r n (fun j k => b' k j))))
        (∀ m : Omega.Nat, Omega.Nat.lt n m → r.eqv
          (det r m (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j))))
          r.zero)

private theorem rejected_law : ¬ arena.Law rejectedGram := fun h =>
  absurd (show (0 : Int) = 1 from (h intRing intRingLaws 0 (fun _ _ => (1 : Int))
    (fun _ _ => (1 : Int)) (fun _ => (1 : Int))).1) (by decide)

def source : Registration arena (type_of% @weighted_gram_determinant) where
  actual := actualGram
  bridge := Iff.rfl
  variation := ⟨@weighted_gram_determinant, rejectedGram, rejected_law⟩
  sensitivity := sensitivity arena.Law actualGram rejectedGram rejected_law
  dependence := dependenceGram

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_gram_determinant) (Realization sigGram) Unit Unit where
  unitName := .str ``weighted_gram_determinant "audit"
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
  readout := some (realize sigGram (fun _ q w =>
    det q.2.2.1 q.2.2.2.1 (fun i k => sumFrom q.2.2.1 q.2.2.2.1 0 (fun j =>
      q.2.2.1.mul (q.2.2.1.mul (q.2.2.2.2.1 i j) (w j)) (q.2.2.2.2.2 k j)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeightedGramDeterminant

namespace WeightedQuotientsDividedDifference

private abbrev arena : Arena where
  signature := sigSum
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (n : Omega.Nat) (p w : Omega.Nat → A) (z z' : A) (u u' : Omega.Nat → A)
      (_ : ∀ j, r.eqv (r.mul (u j) (r.sub (p j) z)) r.one)
      (_ : ∀ j, r.eqv (r.mul (u' j) (r.sub (p j) z')) r.one),
      r.eqv
        (r.mul (sumFrom r n 0 (fun j => r.mul (r.mul (u j) (w j)) (u' j))) (r.sub z z'))
        (r.sub (observed.readout () ⟨A, relation, r, n, w⟩ u)
          (sumFrom r n 0 (fun j => r.mul (u' j) (w j))))

private theorem rejected_law : ¬ arena.Law rejectedSum := fun h =>
  absurd (show (2 : Int) = 1 from h intRing intRingLaws 1 (fun _ => (0 : Int)) (fun _ => (1 : Int))
    (-1 : Int) (1 : Int) (fun _ => (1 : Int)) (fun _ => (-1 : Int)) (fun _ => rfl)
      fun _ => (by decide : (-1 : Int) * (0 - 1) = 1)) (by decide)

def source : Registration arena (type_of% @weighted_quotients_divided_difference) where
  actual := actualSum
  bridge := Iff.rfl
  variation := ⟨@weighted_quotients_divided_difference, rejectedSum, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSum rejectedSum rejected_law
  dependence := dependenceSum

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_quotients_divided_difference) (Realization sigSum) Unit Unit where
  unitName := .str ``weighted_quotients_divided_difference "audit"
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
  readout := some (realize sigSum (fun _ q u =>
    sumFrom q.2.2.1 q.2.2.2.1 0 (fun j => q.2.2.1.mul (u j) (q.2.2.2.2 j))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
    definition := none
    coordinates := #[0, 1, 2, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeightedQuotientsDividedDifference

namespace BorderedWeightedDeterminant

private abbrev arena : Arena where
  signature := sigBordered
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (n : Omega.Nat) (p w z z' : Omega.Nat → A) (u u' : Omega.Nat → Omega.Nat → A)
      (_ : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one)
      (_ : ∀ i j, r.eqv (r.mul (u' i j) (r.sub (p j) (z' i))) r.one),
      r.eqv
        (r.mul
          (observed.readout () ⟨A, relation, r, n, w, u⟩ u')
          (r.mul (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z i)))
            (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z' i)))))
        (r.mul (productFrom r n.succ 0 w) (r.mul (r.square (differences r n.succ 0 p))
          (r.mul (differences r n 1 z) (differences r n 1 z'))))

private theorem rejected_law : ¬ arena.Law rejectedBordered := fun h =>
  absurd (show (0 : Int) = 1 from h intRing intRingLaws 0 (fun _ => (1 : Int)) (fun _ => (1 : Int))
    (fun _ => (0 : Int)) (fun _ => (0 : Int)) (fun _ _ => (1 : Int)) (fun _ _ => (1 : Int))
      (fun _ _ => rfl) (fun _ _ => rfl)) (by decide)

def source : Registration arena (type_of% @bordered_weighted_determinant) where
  actual := actualBordered
  bridge := Iff.rfl
  variation := ⟨@bordered_weighted_determinant, rejectedBordered, rejected_law⟩
  sensitivity := sensitivity arena.Law actualBordered rejectedBordered rejected_law
  dependence := dependenceBordered

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bordered_weighted_determinant) (Realization sigBordered) Unit Unit where
  unitName := .str ``bordered_weighted_determinant "audit"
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
  readout := some (realize sigBordered (fun _ q v =>
    det q.2.2.1 q.2.2.2.1.succ (fun i k => sumFrom q.2.2.1 q.2.2.2.1.succ 0 (fun j =>
      q.2.2.1.mul (q.2.2.1.mul (bordered q.2.2.1 q.2.2.2.2.2 i j) (q.2.2.2.2.1 j))
        (bordered q.2.2.1 v k j)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
    definition := none
    coordinates := #[0, 1, 2, 4, 6, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BorderedWeightedDeterminant

end

end Reg.D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
