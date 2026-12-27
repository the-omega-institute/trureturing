import D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the modulus to be recovered in the statements on remainders. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.EuclideanDivision.DivisibilityObstructions

open _root_.D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun e => nomatch e)

/-- Every number is read as `1`. -/
private def allOne : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩


namespace DeterminedRemainder

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {m d : Nat} (_ : Nat.lt Nat.zero m) (_ : Nat.lt Nat.zero d),
    (∃ f : Nat → Nat, ∀ t, f (divMod t m).remainder = (divMod t d).remainder) ↔
      Omega.Arithmetic.Dvd (R.readout () () d) m

private theorem rejected_law : ¬ arena.Law allOne := by
  intro h
  obtain ⟨f, hf⟩ := (@h 1 2 (Nat.le_refl 1) (Nat.le_succ 1)).mpr ⟨1, rfl⟩
  have zero : f 0 = 0 := hf 0
  have one : f 0 = 1 := hf 1
  exact absurd (zero.symm.trans one) (by decide)

def source : Registration arena (type_of% @remainder_determined_iff_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_determined_iff_dvd, allOne, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allOne rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remainder_determined_iff_dvd) (Realization sig) Unit Unit where
  unitName := .str ``remainder_determined_iff_dvd "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeterminedRemainder

namespace TestableRemainder

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {m d : Nat} (_ : Nat.lt Nat.zero m) (_ : Nat.lt Nat.zero d),
    (∃ accept : Nat → Prop,
      ∀ t, accept (divMod t m).remainder ↔ (divMod t d).remainder = Nat.zero) ↔
      Omega.Arithmetic.Dvd (R.readout () () d) m

private theorem rejected_law : ¬ arena.Law allOne := by
  intro h
  obtain ⟨accept, test⟩ := (@h 1 2 (Nat.le_refl 1) (Nat.le_succ 1)).mpr ⟨1, rfl⟩
  have atZero : accept 0 := (test 0).mpr rfl
  have atOne : (1 : Nat) = 0 := (test 1).mp atZero
  exact absurd atOne (by decide)

def source : Registration arena (type_of% @zero_remainder_testable_iff_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_remainder_testable_iff_dvd, allOne, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allOne rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_remainder_testable_iff_dvd) (Realization sig) Unit Unit where
  unitName := .str ``zero_remainder_testable_iff_dvd "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TestableRemainder

end

end Reg.D5.S3.Arith.EuclideanDivision.DivisibilityObstructions
