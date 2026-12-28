import D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the reading under the two-point form. Each rejected realization replaces it there
by a constant. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm

open _root_.D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio)

noncomputable section

universe u

private abbrev sig : Signature :=
  signature (Type u) (fun X => X → X → FiniteRatio) (fun X => X → X → FiniteRatio)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨PUnit, fun _ _ => .zero, fun _ _ => .one, fun h =>
    absurd (congrArg FiniteRatio.num (congrFun (congrFun h PUnit.unit) PUnit.unit))
      (show ¬ (0 : Int) = 1 by decide)⟩

namespace ReadingLeOne

/-- The reading under the form is replaced by the constant one. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => fun _ _ => .one) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {X : Type u} (κ : X → X → FiniteRatio) (x y : X)
      (_ : (κ x x).Equivalent .one) (_ : (κ y y).Equivalent .one)
      (_ : (κ x y).Equivalent (κ y x)),
      Omega.Iff (FiniteRatio.Le .zero
          (FiniteRatio.pairForm (R.readout () X κ) x y .one FiniteRatio.one.neg))
        ((κ x y).Le .one)

/-- One on the diagonal and two off it. -/
private def large (x y : ULift.{u} Bool) : FiniteRatio :=
  FiniteRatio.ofInt (if x.down = y.down then 1 else 2)

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  absurd (show (2 : Int) ≤ 1 from (h large ⟨false⟩ ⟨true⟩ rfl rfl rfl).1
    (show (0 : Int) ≤ 0 by decide)) (by decide)

def source : Registration arena.{u} (type_of% @reading_le_one_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reading_le_one_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reading_le_one_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``reading_le_one_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadingLeOne

namespace FormNonnegative

/-- The reading under the form is replaced by the constant minus one. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => fun _ _ => FiniteRatio.one.neg) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {X : Type u} (κ : X → X → FiniteRatio) (x y : X)
      (_ : (κ x x).Equivalent .one) (_ : (κ y y).Equivalent .one)
      (_ : (κ x y).Equivalent (κ y x)),
      Omega.Iff (∀ c d, FiniteRatio.Le .zero
          (FiniteRatio.pairForm (R.readout () X κ) x y c d))
        (Omega.And (FiniteRatio.one.neg.Le (κ x y)) ((κ x y).Le .one))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  absurd (show (0 : Int) ≤ -4 from
    (h (X := PUnit) (fun _ _ => .one) PUnit.unit PUnit.unit rfl rfl rfl).2
      ⟨show (-1 : Int) ≤ 1 by decide, show (1 : Int) ≤ 1 by decide⟩ .one .one) (by decide)

def source : Registration arena.{u} (type_of% @form_nonnegative_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@form_nonnegative_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@form_nonnegative_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``form_nonnegative_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "arg", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormNonnegative

end

end Reg.D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
