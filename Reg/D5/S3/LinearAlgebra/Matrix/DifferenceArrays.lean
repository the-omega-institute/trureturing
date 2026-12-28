import D5.S3.LinearAlgebra.Matrix.DifferenceArrays
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a difference of two positions and of its negative multiple. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.DifferenceArrays

open _root_.D5.S3.LinearAlgebra.Matrix.DifferenceArrays
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.DifferenceArray

noncomputable section

universe u

/-- An index set with two elements in every universe. -/
private abbrev Bit : Type u := ULift.{u} Bool

/-- The numbers 0 and 1 attached to the two indices. -/
private abbrev mark (b : Bit.{u}) : Int := cond b.down 1 0

private abbrev sigDifference : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ I : Type u, Σ _ : CommRingOps A relation,
    Σ _ : I → A, I)
    (fun p => p.2.2.1) (fun p => p.1)

private def actualDifference : Realization sigDifference.{u} :=
  realize sigDifference (fun _ q k =>
    q.2.2.2.1.sub (q.2.2.2.2.1 q.2.2.2.2.2) (q.2.2.2.2.1 k)) (fun e => nomatch e)

/-- Every difference is replaced by zero. -/
private def rejectedDifference : Realization sigDifference.{u} :=
  realize sigDifference (fun _ q _ => q.2.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceDifference : ObservationalDependence sigDifference.{u} actualDifference
  := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, Bit, intRing, mark, ⟨true⟩⟩, ⟨true⟩, ⟨false⟩, fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

private abbrev sigReciprocal : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ I : Type u, Σ _ : CommRingOps A relation,
    Σ _ : A, Σ _ : I → A, I)
    (fun p => p.2.2.1) (fun p => p.1)

private def actualReciprocal : Realization sigReciprocal.{u} :=
  realize sigReciprocal (fun _ q k => q.2.2.2.1.neg
    (q.2.2.2.1.mul q.2.2.2.2.1 (q.2.2.2.1.sub (q.2.2.2.2.2.1 q.2.2.2.2.2.2) (q.2.2.2.2.2.1 k))))
      (fun e => nomatch e)

/-- Every entry is replaced by zero. -/
private def rejectedReciprocal : Realization sigReciprocal.{u} :=
  realize sigReciprocal (fun _ q _ => q.2.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceReciprocal : ObservationalDependence sigReciprocal.{u} actualReciprocal
  := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, Bit, intRing, (1 : Int), mark, ⟨false⟩⟩, ⟨false⟩, ⟨true⟩, fun h =>
    absurd (show (0 : Int) = 1 from h) (by decide)⟩

namespace ArrayOfDifferencesIff

private abbrev arena : Arena where
  signature := sigDifference.{u}
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {I : Type u} (r : CommRingOps A relation)
      (_ : r.Laws) (_ : I),
      Omega.And
        (∀ v : I → I → A,
          Omega.Iff (∀ j k l, r.eqv (r.add (v j k) (v k l)) (v j l))
            (Omega.Exists (fun s : I → A => ∀ j k, r.eqv (v j k) (observed.readout () ⟨A, relation,
              I, r, s, j⟩ k))))
        (∀ s t : I → A, (∀ j k, r.eqv (r.sub (s j) (s k)) (r.sub (t j) (t k))) →
          Omega.Exists (fun c : A => ∀ j, r.eqv (s j) (r.add (t j) c)))

private theorem rejected_law : ¬ arena.{u}.Law rejectedDifference.{u} := fun h => by
  obtain ⟨_, e⟩ := ((h intRing intRingLaws (⟨true⟩ : Bit.{u})).1
    fun j k => intRing.sub (mark j) (mark k)).mp
      (((array_of_differences_iff intRing intRingLaws (⟨true⟩ : Bit.{u})).1 _).mpr
        ⟨mark, fun _ _ => rfl⟩)
  exact absurd (show (1 : Int) = 0 from e ⟨true⟩ ⟨false⟩) (by decide)

def source : Registration arena.{u} (type_of% @array_of_differences_iff.{u}) where
  actual := actualDifference
  bridge := Iff.rfl
  variation := ⟨@array_of_differences_iff, rejectedDifference, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualDifference rejectedDifference rejected_law
  dependence := dependenceDifference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@array_of_differences_iff.{u}) (Realization sigDifference.{u}) Unit Unit where
  unitName := .str ``array_of_differences_iff "audit"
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
  readout := some (realize sigDifference (fun _ q k =>
    q.2.2.2.1.sub (q.2.2.2.2.1 q.2.2.2.2.2) (q.2.2.2.2.1 k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.DifferenceArrays
    definition := none
    coordinates := #[0, 1, 2, 3, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg",
        "arg", "body", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ArrayOfDifferencesIff

namespace ReciprocalArrayIff

private abbrev arena : Arena where
  signature := sigReciprocal.{u}
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {I : Type u} (r : CommRingOps A relation)
      (_ : r.Laws) (_ : I) (c d : A) (_ : r.eqv (r.mul c d) r.one) (a b : I → I → A),
      Omega.Iff
        (Omega.And (∀ j k, r.eqv (a j k) r.one)
          (∀ j k l, Omega.And (r.eqv (r.sub (r.add (a j k) (a k l)) (a j l)) r.one)
            (r.eqv (r.sub (r.add (b j k) (b k l)) (b j l)) r.zero)))
        (Omega.Exists (fun s : I → A => ∀ j k, Omega.And (r.eqv (a j k) r.one)
          (r.eqv (b j k) (observed.readout () ⟨A, relation, I, r, c, s, j⟩ k))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedReciprocal.{u} := fun h => by
  obtain ⟨_, e⟩ := (h intRing intRingLaws (⟨true⟩ : Bit.{u}) (1 : Int) (1 : Int) rfl
    (fun _ _ => (1 : Int)) fun j k => intRing.neg (intRing.mul 1
      (intRing.sub (mark j) (mark k)))).mp ((reciprocal_array_iff intRing intRingLaws
        (⟨true⟩ : Bit.{u}) (1 : Int) (1 : Int) rfl _ _).mpr ⟨mark, fun _ _ => ⟨rfl, rfl⟩⟩)
  exact absurd (show (1 : Int) = 0 from (e ⟨false⟩ ⟨true⟩).2) (by decide)

def source : Registration arena.{u} (type_of% @reciprocal_array_iff.{u}) where
  actual := actualReciprocal
  bridge := Iff.rfl
  variation := ⟨@reciprocal_array_iff, rejectedReciprocal, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualReciprocal rejectedReciprocal rejected_law
  dependence := dependenceReciprocal

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reciprocal_array_iff.{u}) (Realization sigReciprocal.{u}) Unit Unit where
  unitName := .str ``reciprocal_array_iff "audit"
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
  readout := some (realize sigReciprocal (fun _ q k => q.2.2.2.1.neg
    (q.2.2.2.1.mul q.2.2.2.2.1 (q.2.2.2.1.sub (q.2.2.2.2.2.1 q.2.2.2.2.2.2) (q.2.2.2.2.2.1 k))))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.DifferenceArrays
    definition := none
    coordinates := #[0, 1, 2, 3, 6, 11, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReciprocalArrayIff

end

end Reg.D5.S3.LinearAlgebra.Matrix.DifferenceArrays
