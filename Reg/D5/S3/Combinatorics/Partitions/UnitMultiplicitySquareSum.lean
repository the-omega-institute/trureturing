import D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! The observation of the sum of the squares of the multiplicities. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum

open _root_.D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.SquareMultiplicity

noncomputable section

private abbrev sigSquares : Signature :=
  signature (Unit) (fun _ => List Nat) (fun _ => Nat)

private def actualSquares : Realization sigSquares :=
  realize sigSquares (fun _ _ l => squares (positive l)) (fun e => nomatch e)

/-- Every sum of squares is replaced by zero. -/
private def rejectedSquares : Realization sigSquares :=
  realize sigSquares (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceSquares : ObservationalDependence sigSquares actualSquares := by
  intro ⟨⟩
  exact ⟨(), [], [0], fun h => nomatch h⟩

namespace MultiplicitiesOneIffSquareSumLt

private abbrev arena : Arena where
  signature := sigSquares
  Law observed :=
      Omega.And
        (∀ l : Omega.List Omega.Nat, Omega.Iff (AllZero l)
          (Omega.Nat.lt (observed.readout () () l) (total (positive l)).succ.succ))
        (∀ l : Omega.List Omega.Nat, AllZero l →
          Omega.Eq (squares (positive (.cons 1 l))) (total (positive (.cons 1 l))).succ.succ)

private theorem rejected_law : ¬ arena.Law rejectedSquares := fun h =>
  nomatch (show (1 : Nat) = 0 from ((h.1 [1]).mpr (Nat.succ_pos _)).1)

def source : Registration arena (type_of% @multiplicities_one_iff_square_sum_lt) where
  actual := actualSquares
  bridge := Iff.rfl
  variation := ⟨@multiplicities_one_iff_square_sum_lt, rejectedSquares, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSquares rejectedSquares rejected_law
  dependence := dependenceSquares

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@multiplicities_one_iff_square_sum_lt) (Realization sigSquares) Unit Unit where
  unitName := .str ``multiplicities_one_iff_square_sum_lt "audit"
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
  readout := some (realize sigSquares (fun _ _ l => squares (positive l)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MultiplicitiesOneIffSquareSumLt

end

end Reg.D5.S3.Combinatorics.Partitions.UnitMultiplicitySquareSum
