import D5.S3.Algebra.ThreeAxisWords
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the unit action, of the shift, of the code and of a product in the
statements on axiswise affine words. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.ThreeAxisWords

open _root_.D5.S3.Algebra.ThreeAxisWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.ClosedWord

noncomputable section

/-- The word that adds the vector `(1, 1, 1)`. -/
private abbrev shifted : Word := ⟨Point.one, Point.one⟩

/-- The word that sends every vector to zero. -/
private abbrev collapse : Word := Word.constant Point.zero

namespace Composition

private abbrev sig : Signature :=
  signature Unit (fun _ => Point) (fun _ => Point)

private def actual : Realization sig :=
  realize sig (fun _ _ x => Word.unit.act x) (fun e => nomatch e)

/-- The unit word sends every vector to zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Point.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ (P Q : Word) (x : Point), (P.comp Q).act x = P.act (Q.act x)) ∧
    (∀ x : Point, R.readout () () x = x) ∧
    (∀ P Q R : Word, (P.comp Q).comp R = P.comp (Q.comp R)) ∧
    (∀ P : Word, Word.unit.comp P = P) ∧ ∀ P : Word, P.comp Word.unit = P

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch congrArg Point.first (h.2.1 Point.one)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), Point.zero, Point.one, fun h => nomatch congrArg Point.first h⟩

def source : Registration arena (type_of% @monoid_of_actions) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@monoid_of_actions, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@monoid_of_actions) (Realization sig) Unit Unit where
  unitName := .str ``monoid_of_actions "audit"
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
  readout := some (realize sig (fun _ _ x => Word.unit.act x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Composition

namespace TwoValues

private abbrev sig : Signature :=
  signature Unit (fun _ => Word) (fun _ => Point)

private def actual : Realization sig :=
  realize sig (fun _ _ P => P.act Point.zero) (fun e => nomatch e)

/-- Every word sends zero to zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => Point.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ P : Word, R.readout () () P = P.shift ∧
      (P.act Point.one).add (P.act Point.zero) = P.mult) ∧
    ∀ P Q : Word, P = Q ↔
      P.act Point.zero = Q.act Point.zero ∧ P.act Point.one = Q.act Point.one

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch congrArg Point.first (h.1 shifted).1

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), Word.unit, shifted, fun h => nomatch congrArg Point.first h⟩

def source : Registration arena (type_of% @word_determined_by_two_values) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_determined_by_two_values, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_determined_by_two_values) (Realization sig) Unit Unit where
  unitName := .str ``word_determined_by_two_values "audit"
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
  readout := some (realize sig (fun _ _ P => P.act Point.zero)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoValues

namespace Codes

private abbrev sig : Signature :=
  signature Unit (fun _ => Word) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ P => P.code) (fun e => nomatch e)

/-- Every code is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ P Q : Word, P.code = Q.code ↔ P = Q) ∧
    (∀ n : Nat, (∃ P : Word, R.readout () () P = n) ↔ Nat.lt n 4096) ∧
    Word.unit.code = 1344

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, zero_eq_one⟩ := (h.2.1 1).mpr (show 1 < 4096 by decide)
  exact Nat.zero_ne_one zero_eq_one

private theorem dependence : ObservationalDependence sig actual :=
  fun () => ⟨(), Word.constant Point.zero, Word.constant Point.one,
    fun h => absurd h (by decide)⟩

def source : Registration arena (type_of% @codes_below_4096) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@codes_below_4096, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@codes_below_4096) (Realization sig) Unit Unit where
  unitName := .str ``codes_below_4096 "audit"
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
  readout := some (realize sig (fun _ _ P => P.code)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWords
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Codes

namespace Absorption

private abbrev sig : Signature :=
  signature Word (fun _ => Word) (fun _ => Word)

private def actual : Realization sig :=
  realize sig (fun _ P Q => P.comp Q) (fun e => nomatch e)

/-- Every product is replaced by its left factor. -/
private def rejected : Realization sig :=
  realize sig (fun _ P _ => P) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {P Q : Word} (_ : P.Idempotent) (_ : Q.Idempotent),
    R.readout () P Q = P ↔ ∀ i, P.Keeps i → Q.Keeps i

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch (h (P := Word.unit) (Q := collapse) rfl rfl).mp rfl .first rfl

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨Word.unit, Word.unit, collapse, fun h => nomatch congrArg (fun P => P.mult.first) h⟩

def source : Registration arena (type_of% @idempotent_absorption_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@idempotent_absorption_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_absorption_iff) (Realization sig) Unit Unit where
  unitName := .str ``idempotent_absorption_iff "audit"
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
  readout := some (realize sig (fun _ P Q => P.comp Q)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.ThreeAxisWords
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Absorption

end

end Reg.D5.S3.Algebra.ThreeAxisWords
