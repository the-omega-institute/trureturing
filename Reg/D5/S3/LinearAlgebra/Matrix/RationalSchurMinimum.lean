import D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the eliminated coordinates in the completed squares and in the
lower bounds by a Schur residual. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum

open _root_.D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio)
open Omega.LagrangeSchur

noncomputable section

namespace DiagonalSchurCompletion

private abbrev sig : Signature :=
  signature Unit (fun _ => Sequence DiagonalCoordinate) (fun _ => Sequence DiagonalCoordinate)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- One eliminated coordinate with coupling `-1`, pivot `1` and value `1`. -/
private def single : Sequence DiagonalCoordinate :=
  .cons ⟨FiniteRatio.one.neg, .one, .one⟩ .nil

/-- Every sequence is replaced by `single`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => single) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a x : FiniteRatio) (xs : Sequence DiagonalCoordinate)
      (_ : xs.All (fun p => Omega.Not (Omega.Eq p.c.num Omega.Int.zero))),
      FiniteRatio.Equivalent
        ((a.mul x.square).add (diagonalPivotForm x xs))
        (((a.sub (diagonalCorrection xs)).mul x.square).add
          (diagonalSquares x (R.readout () () xs)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from h .zero .zero .nil True.intro) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, single, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @diagonal_schur_completion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_schur_completion, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_schur_completion) (Realization sig) Unit Unit where
  unitName := .str ``diagonal_schur_completion "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiagonalSchurCompletion

namespace VectorSchurCompletion

private abbrev sig : Signature :=
  signature Unit (fun _ => Sequence CoupledRow) (fun _ => Sequence CoupledRow)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- One eliminated coordinate with coupling row `(-1, -1, …)`, pivot `1` and value `1`. -/
private def single : Sequence CoupledRow :=
  .cons ⟨fun _ => FiniteRatio.one.neg, .one, .one⟩ .nil

/-- Every sequence of rows is replaced by `single`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => single) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a : FiniteRatio) (n : Nat) (x : Nat → FiniteRatio) (rows : Sequence CoupledRow)
      (_ : rows.All (fun p => Omega.Not (Omega.Eq p.pivot.num Omega.Int.zero))),
      FiniteRatio.Equivalent (vectorForm a n x rows)
        ((vectorSchurValue a n x rows).add
          (diagonalSquares FiniteRatio.one (evaluateRows n x (R.readout () () rows))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from h .zero 0 (fun _ => .one) .nil True.intro) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, single, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @vector_schur_completion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vector_schur_completion, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vector_schur_completion) (Realization sig) Unit Unit where
  unitName := .str ``vector_schur_completion "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VectorSchurCompletion

namespace DiagonalSchurMinimum

private abbrev sig : Signature :=
  signature Unit (fun _ => Sequence DiagonalCoordinate) (fun _ => Sequence DiagonalCoordinate)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- One eliminated coordinate with coupling `-1`, pivot `1` and value `1`. -/
private def single : Sequence DiagonalCoordinate :=
  .cons ⟨FiniteRatio.one.neg, .one, .one⟩ .nil

/-- Every sequence is replaced by `single`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => single) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a x : FiniteRatio) (xs : Sequence DiagonalCoordinate)
      (_ : xs.All (fun p => FiniteRatio.zero.Lt p.c)),
      ((a.sub (diagonalCorrection xs)).mul x.square).Le
          ((a.mul x.square).add (diagonalPivotForm x (R.readout () () xs))) ∧
        FiniteRatio.Equivalent
          ((a.mul x.square).add (diagonalPivotForm x (diagonalMinPoint x xs)))
          ((a.sub (diagonalCorrection xs)).mul x.square)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from (h .zero .one .nil True.intro).1) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, single, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @diagonal_schur_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_schur_minimum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_schur_minimum) (Realization sig) Unit Unit where
  unitName := .str ``diagonal_schur_minimum "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiagonalSchurMinimum

namespace VectorSchurMinimum

private abbrev sig : Signature :=
  signature Unit (fun _ => Sequence CoupledRow) (fun _ => Sequence CoupledRow)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- One eliminated coordinate with coupling row `(-1, -1, …)`, pivot `1` and value `1`. -/
private def single : Sequence CoupledRow :=
  .cons ⟨fun _ => FiniteRatio.one.neg, .one, .one⟩ .nil

/-- Every sequence of rows is replaced by `single`. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => single) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a : FiniteRatio) (n : Nat) (x : Nat → FiniteRatio) (rows : Sequence CoupledRow)
      (_ : rows.All (fun p => FiniteRatio.zero.Lt p.pivot)),
      (vectorSchurValue a n x rows).Le (vectorForm a n x (R.readout () () rows)) ∧
        FiniteRatio.Equivalent
          (diagonalForm a FiniteRatio.one
            (diagonalMinPoint FiniteRatio.one (evaluateRows n x rows)))
          (vectorSchurValue a n x rows)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from (h .zero 1 (fun _ => .one) .nil True.intro).1) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, single, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

def source : Registration arena (type_of% @vector_schur_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vector_schur_minimum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vector_schur_minimum) (Realization sig) Unit Unit where
  unitName := .str ``vector_schur_minimum "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VectorSchurMinimum

end

end Reg.D5.S3.LinearAlgebra.Matrix.RationalSchurMinimum
