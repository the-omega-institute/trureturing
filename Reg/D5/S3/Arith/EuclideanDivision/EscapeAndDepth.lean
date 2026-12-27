import D5.S3.Arith.EuclideanDivision.EscapeAndDepth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the list and of a listed number in the statements on prime escape. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.EuclideanDivision.EscapeAndDepth

open _root_.D5.S3.Arith.EuclideanDivision.EscapeAndDepth
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic hiding prime_escape_iff_prod_pos

noncomputable section

private instance (a b : Nat) : Decidable (Nat.lt a b) := Nat.decLt a b

private abbrev sig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩

/-- Every number is read as `1`. -/
private def allOne : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev listSig : Signature := signature Unit (fun _ => NatList) (fun _ => NatList)

private def actualList : Realization listSig :=
  realize listSig (fun _ _ s => s) (fun e => nomatch e)

/-- Every list is read as the empty list. -/
private def allEmpty : Realization listSig :=
  realize listSig (fun _ _ _ => .nil) (fun e => nomatch e)

private theorem listDependence : ObservationalDependence listSig actualList := by
  intro _
  exact ⟨(), .nil, .cons 0 .nil, fun h : NatList.nil = .cons 0 .nil => nomatch h⟩

namespace PrimeEscape

private abbrev arena : Arena where
  signature := listSig
  Law R := ∀ s : NatList,
    (∃ p, IsPrime p ∧ Omega.Arithmetic.Dvd p s.prod.succ ∧ ¬ NatList.Mem p s) ↔
      Nat.lt Nat.zero (R.readout () () s).prod

private theorem rejected_law : ¬ arena.Law allEmpty := by
  intro h
  have positive := (prime_escape_iff_prod_pos (.cons 0 .nil)).mp
    ((h (.cons 0 .nil)).mpr (Nat.le_refl 1))
  exact absurd positive (by decide)

def source : Registration arena (type_of% @prime_escape_iff_prod_pos) where
  actual := actualList
  bridge := Iff.rfl
  variation := ⟨@prime_escape_iff_prod_pos, allEmpty, rejected_law⟩
  sensitivity := sensitivity arena.Law actualList allEmpty rejected_law
  dependence := listDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_escape_iff_prod_pos) (Realization listSig) Unit Unit where
  unitName := .str ``prime_escape_iff_prod_pos "audit"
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
  readout := some (realize listSig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.EscapeAndDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeEscape

namespace SuccessorRemainder

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s : NatList) {p : Nat} (_ : Nat.lt Omega.Nat.one p) (_ : NatList.Mem p s),
    (divMod s.prod.succ (R.readout () () p)).remainder = Omega.Nat.one

private theorem rejected_law : ¬ arena.Law allOne := by
  intro h
  exact absurd (@h (.cons 2 .nil) 2 (Nat.le_refl 2) (.inl rfl)) (by decide)

def source : Registration arena (type_of% @remainder_succ_prod_eq_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_succ_prod_eq_one, allOne, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allOne rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remainder_succ_prod_eq_one) (Realization sig) Unit Unit where
  unitName := .str ``remainder_succ_prod_eq_one "audit"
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
    owner := `D5.S3.Arith.EuclideanDivision.EscapeAndDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SuccessorRemainder

end

end Reg.D5.S3.Arith.EuclideanDivision.EscapeAndDepth
