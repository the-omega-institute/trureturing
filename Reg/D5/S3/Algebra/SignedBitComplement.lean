import D5.S3.Algebra.SignedBitComplement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a bitwise "and", of the signed complement and of a join in the
statements on six-bit words. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.SignedBitComplement

open _root_.D5.S3.Algebra.SignedBitComplement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (F4)
open Omega.ClosedWord

noncomputable section

namespace DeMorgan

private abbrev sig : Signature :=
  signature Point (fun _ => Point) (fun _ => Point)

private def actual : Realization sig :=
  realize sig (fun _ x y => x.meet y) (fun e => nomatch e)

/-- Every bitwise "and" is replaced by its first argument. -/
private def rejected : Realization sig :=
  realize sig (fun _ x _ => x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ x : Point, x.complement.complement = x) ∧
    (∀ x y : Point, Point.complement (R.readout () x y) = x.complement.join y.complement) ∧
    ∀ x y : Point, (x.join y).complement = x.complement.meet y.complement

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch congrArg Point.first (h.2.1 Point.one Point.zero)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨Point.one, Point.zero, Point.one, fun h => nomatch congrArg Point.first h⟩

def source : Registration arena (type_of% @involution_exchanges_and_or) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@involution_exchanges_and_or, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@involution_exchanges_and_or) (Realization sig) Unit Unit where
  unitName := .str ``involution_exchanges_and_or "audit"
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
  readout := some (realize sig (fun _ x y => x.meet y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SignedBitComplement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeMorgan

namespace Fixed

private abbrev sig : Signature :=
  signature Unit (fun _ => Point) (fun _ => Point)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x.complement) (fun e => nomatch e)

/-- Every word is its own complement. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x : Point,
    (R.readout () () x = x ↔ ∀ i, ¬ (x.get i).high = (x.get i).low) ∧
      (x.complement = x ↔
        x.code = 21 ∨ x.code = 22 ∨ x.code = 25 ∨ x.code = 26 ∨
        x.code = 37 ∨ x.code = 38 ∨ x.code = 41 ∨ x.code = 42)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  (h Point.zero).1.mp rfl .first rfl

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), Point.zero, Point.one, fun h => nomatch congrArg Point.first h⟩

def source : Registration arena (type_of% @fixed_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_iff) (Realization sig) Unit Unit where
  unitName := .str ``fixed_iff "audit"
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
  readout := some (realize sig (fun _ _ x => x.complement)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SignedBitComplement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fixed

namespace FullJoin

private abbrev sig : Signature :=
  signature Unit (fun _ => Point) (fun _ => Point)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x.join x.complement) (fun e => nomatch e)

/-- Every join has all six bits set. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Point.const F4.three) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x : Point,
    (R.readout () () x = Point.const F4.three ↔ ∀ i, (x.get i).high = (x.get i).low) ∧
      ((x.join x.complement).code = 63 ↔
        x.code = 0 ∨ x.code = 3 ∨ x.code = 12 ∨ x.code = 15 ∨
        x.code = 48 ∨ x.code = 51 ∨ x.code = 60 ∨ x.code = 63)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch (h Point.one).1.mp rfl .first

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), Point.zero, Point.one, fun h => nomatch congrArg Point.first h⟩

def source : Registration arena (type_of% @join_full_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@join_full_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@join_full_iff) (Realization sig) Unit Unit where
  unitName := .str ``join_full_iff "audit"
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
  readout := some (realize sig (fun _ _ x => x.join x.complement)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.SignedBitComplement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullJoin

end

end Reg.D5.S3.Algebra.SignedBitComplement
