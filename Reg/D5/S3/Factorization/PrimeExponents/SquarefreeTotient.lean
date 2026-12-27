import D5.S3.Factorization.PrimeExponents.SquarefreeTotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the totient of a number. The rejected realization gives every number the totient
zero. The number one refutes it. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Factorization.PrimeExponents.SquarefreeTotient

open _root_.D5.S3.Factorization.PrimeExponents.SquarefreeTotient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic (NatList totient)

noncomputable section

namespace CoprimeCount

private abbrev Params := Unit

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => Omega.Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ n => totient n)
    (fun e => nomatch e)

/-- Every totient is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ n : Omega.Nat,
    Omega.Exists (fun s : NatList => Omega.And (Omega.Eq (R.readout () () n) s.length)
      (Omega.And (NatList.Distinct s)
        (∀ k, Omega.Iff (NatList.Mem k s) (Omega.And (Omega.Nat.lt k n)
          (Omega.Eq (Omega.Arithmetic.gcd k n) Omega.Nat.one)))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨s, length, _, member⟩ := h 1
  have zero : NatList.Mem 0 s := (member 0).2 ⟨Nat.succ_pos 0, rfl⟩
  cases s with
  | nil => exact zero
  | cons _ _ => exact Nat.succ_ne_zero _ length.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @totient_counts_coprime_numbers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@totient_counts_coprime_numbers, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@totient_counts_coprime_numbers) (Realization sig) Unit Unit where
  unitName := .str ``totient_counts_coprime_numbers "audit"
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
  readout := some (realize sig (fun _ _ n => totient n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.SquarefreeTotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoprimeCount

end

end Reg.D5.S3.Factorization.PrimeExponents.SquarefreeTotient
