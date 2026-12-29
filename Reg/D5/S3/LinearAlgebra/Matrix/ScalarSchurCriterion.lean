import D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the coefficient of `x²` in the sign criteria. The rejected realization replaces
one occurrence by one. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion

open _root_.D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio)
open Omega.LagrangeSchur (scalarForm schurCorrection)

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- One occurrence of the coefficient of `x²` is replaced by one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .one) (fun e => nomatch e)

private def minusOne : FiniteRatio := FiniteRatio.one.neg

private theorem zero_lt_one : FiniteRatio.Lt .zero .one :=
  ⟨show (0 : Int) ≤ 1 by decide, fun h => absurd (show (0 : Int) = 1 from h) (by decide)⟩

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .zero, .one, fun h =>
    absurd (show (0 : Int) = 1 from congrArg FiniteRatio.num h) (by decide)⟩

namespace FormNonnegativeIff

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ a b c : FiniteRatio,
      Omega.Iff
        (∀ x y : FiniteRatio, FiniteRatio.Le FiniteRatio.zero (scalarForm a b c x y))
        (Omega.Or
          (Omega.And (FiniteRatio.Lt FiniteRatio.zero c)
            (FiniteRatio.Le FiniteRatio.zero (a.sub (schurCorrection b c))))
          (Omega.And (c.Equivalent FiniteRatio.zero)
            (Omega.And (b.Equivalent FiniteRatio.zero)
              (FiniteRatio.Le FiniteRatio.zero (R.readout () () a)))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from (h minusOne .zero .zero).2
    (Or.inr ⟨rfl, rfl, show (0 : Int) ≤ 1 by decide⟩) .one .zero) (by decide)

def source : Registration arena (type_of% @form_nonnegative_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@form_nonnegative_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@form_nonnegative_iff) (Realization sig) Unit Unit where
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
    owner := `D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormNonnegativeIff

namespace FormPositiveIff

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ a b c : FiniteRatio,
      Omega.Iff
        (∀ x y : FiniteRatio,
          Omega.Not (Omega.And (x.Equivalent FiniteRatio.zero) (y.Equivalent FiniteRatio.zero)) →
          FiniteRatio.Lt FiniteRatio.zero (scalarForm a b c x y))
        (Omega.And (FiniteRatio.Lt FiniteRatio.zero c)
          (FiniteRatio.Lt FiniteRatio.zero ((R.readout () () a).sub (schurCorrection b c))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from ((h minusOne .zero .one).2
    ⟨zero_lt_one, zero_lt_one⟩ .one .zero
    (fun e => absurd (show (1 : Int) = 0 from e.1) (by decide))).1) (by decide)

def source : Registration arena (type_of% @form_positive_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@form_positive_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@form_positive_iff) (Realization sig) Unit Unit where
  unitName := .str ``form_positive_iff "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormPositiveIff

namespace FormNonnegativeIffCoefficients

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ a b c : FiniteRatio,
      Omega.Iff
        (∀ x y : FiniteRatio, FiniteRatio.Le FiniteRatio.zero (scalarForm a b c x y))
        (Omega.And (FiniteRatio.Le FiniteRatio.zero (R.readout () () a))
          (Omega.And (FiniteRatio.Le FiniteRatio.zero c)
            (FiniteRatio.Le b.square (a.mul c))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from (h minusOne .zero .zero).2
    ⟨show (0 : Int) ≤ 1 by decide, show (0 : Int) ≤ 0 by decide, show (0 : Int) ≤ 0 by decide⟩
    .one .zero) (by decide)

def source : Registration arena (type_of% @form_nonnegative_iff_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@form_nonnegative_iff_coefficients, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@form_nonnegative_iff_coefficients) (Realization sig) Unit Unit where
  unitName := .str ``form_nonnegative_iff_coefficients "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FormNonnegativeIffCoefficients

end

end Reg.D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
