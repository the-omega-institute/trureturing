import D5.S3.Arith.EuclideanDivision.PrimeCharacterization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the prime in the statement on prime divisors of list products. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.EuclideanDivision.PrimeCharacterization

open _root_.D5.S3.Arith.EuclideanDivision.PrimeCharacterization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic (IsPrime Dvd NatList)

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun e => nomatch e)

/-- Every number is read as `1`. -/
private def constant : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩

private theorem prime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d ⟨k, hk⟩ => ?_⟩
  have le : d ≤ 2 := Nat.le_of_dvd (by decide) ⟨k, hk⟩
  have pos : d ≠ 0 := by
    intro e
    rw [e] at hk
    exact absurd (hk.trans (Nat.zero_mul k)) (by decide)
  have : d = 1 ∨ d = 2 := by omega
  exact this

namespace DivisorOfProduct

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p : Nat} (_ : IsPrime p) (s : NatList),
      Dvd p s.prod ↔ ∃ m, NatList.Mem m s ∧ Dvd (R.readout () () p) m

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  exact prime_two.not_dvd_one
    ((h prime_two (.cons 1 .nil)).2 ⟨1, Or.inl rfl, ⟨1, rfl⟩⟩)

def source : Registration arena (type_of% @prime_dvd_prod_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_dvd_prod_iff, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_dvd_prod_iff) (Realization sig) Unit Unit where
  unitName := .str ``prime_dvd_prod_iff "audit"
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
    owner := `D5.S3.Arith.EuclideanDivision.PrimeCharacterization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DivisorOfProduct

end

end Reg.D5.S3.Arith.EuclideanDivision.PrimeCharacterization
