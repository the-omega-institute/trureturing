import D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a word and of its junction scalars in the statements on the
rotation of a quaternion word. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator

open _root_.D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Hurwitz
open Omega.Hurwitz.FreeGroup hiding reduced_iff_exact_denominator
open Omega.Geometry.Cayley3D (adjointMatrixNum adjointMatrix)

noncomputable section

/-- The word with the letters `1 + 2i` and `1 - 2i`. -/
private abbrev cancelled : Word := .cons .iPos (.cons .iNeg .nil)

namespace RankOne

private abbrev sig : Signature :=
  signature Generator (fun _ => Word) (fun _ => Residue)

private def actual : Realization sig :=
  realize sig (fun _ g w => junctionProduct g w) (fun e => nomatch e)

/-- Every product of junction scalars is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (g : Generator) (w : Word),
    Rotation5.reduce (adjointMatrixNum (evalQuat (.cons g w))) =
        Rotation5.outer (junctionProduct g w) (rotationColumn g) (rotationRow (lastLetter g w)) ∧
      (¬ R.readout () g w = Residue.zero ↔ IsReduced (.cons g w))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  (h .iPos .nil).2.mpr ⟨trivial, trivial⟩ rfl

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨.iPos, .nil, .cons .iNeg .nil,
    fun h => absurd (congrArg Residue.toNat h) (by decide)⟩

def source : Registration arena (type_of% @scaled_rotation_rank_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaled_rotation_rank_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_rotation_rank_one) (Realization sig) Unit Unit where
  unitName := .str ``scaled_rotation_rank_one "audit"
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
  readout := some (realize sig (fun _ g w => junctionProduct g w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankOne

namespace ExactDenominator

private abbrev sig : Signature :=
  signature Unit (fun _ => Word) (fun _ => Word)

private def actual : Realization sig :=
  realize sig (fun _ _ w => w) (fun e => nomatch e)

/-- Every word is replaced by the empty word. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .nil) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ w : Word, (adjointMatrix (evalQuat w)).den = powFive w.length ∧
    (IsReduced (R.readout () () w) ↔ ∀ d : Nat,
      (adjointMatrix (evalQuat w)).Clears d ↔ Omega.Arithmetic.Dvd (powFive w.length) d)

private theorem cancelled_not_reduced : ¬ IsReduced cancelled := fun h => nomatch h.1

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  cancelled_not_reduced
    ((reduced_iff_exact_denominator cancelled).2.mpr ((h cancelled).2.mp trivial))

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), .nil, cancelled, fun h => nomatch h⟩

def source : Registration arena (type_of% @reduced_iff_exact_denominator) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reduced_iff_exact_denominator, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reduced_iff_exact_denominator) (Realization sig) Unit Unit where
  unitName := .str ``reduced_iff_exact_denominator "audit"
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
  readout := some (realize sig (fun _ _ w => w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactDenominator

end

end Reg.D5.S3.Quantum.AURICOmega.Hurwitz.WordRotationDenominator
