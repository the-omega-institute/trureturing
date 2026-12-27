import D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.PrimeExponents.SmallPrimes
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the product of a list of primes and of the exponent of a prime. The rejected
realizations replace each of them by zero. The numbers one and two refute them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition

open _root_.D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic (IsPrime NatList valuation)
open _root_.Reg.Support.PrimeExponents.SmallPrimes

noncomputable section

namespace PrimeList

private abbrev Params := Unit

private abbrev sig : Signature :=
  signature Params (fun _ => NatList)
    (fun _ => Omega.Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s.prod)
    (fun e => nomatch e)

/-- The product of the list of primes is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (_ : Omega.Nat.lt Omega.Nat.zero n),
    Omega.Exists (fun s : NatList =>
      Omega.And (Omega.And (NatList.AllPrime s) (Omega.Eq (R.readout () () s) n))
        (∀ t, NatList.AllPrime t → Omega.Eq t.prod n → NatList.Perm t s))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, ⟨_, h⟩, _⟩ := h 1 (Nat.le_refl 1)
  exact Nat.zero_ne_one h

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .cons 0 .nil, .nil, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @prime_list_unique_up_to_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_list_unique_up_to_order, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_list_unique_up_to_order) (Realization sig) Unit Unit where
  unitName := .str ``prime_list_unique_up_to_order "audit"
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
  readout := some (realize sig (fun _ _ s => s.prod)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeList

namespace PowerProduct

private abbrev Params := Omega.Nat

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => Omega.Nat)

private def actual : Realization sig :=
  realize sig (fun _ n p => valuation p n)
    (fun e => nomatch e)

/-- Every exponent is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {n : Omega.Nat} (_ : Omega.Nat.lt Omega.Nat.zero n) {s : NatList}
    (_ : NatList.AllPrime s) (_ : NatList.Distinct s),
    Omega.Iff (Omega.Eq (NatList.powers s (fun p => R.readout () n p)).prod n)
      (∀ p, IsPrime p → Omega.Arithmetic.Dvd p n → NatList.Mem p s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have g : 1 = 2 := (h (n := 2) (Nat.succ_pos 1) all_prime all_distinct).2 fun _ => mem_of_dvd
  exact absurd g (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨2, 3, 2, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @prime_power_product_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_power_product_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_power_product_iff) (Realization sig) Unit Unit where
  unitName := .str ``prime_power_product_iff "audit"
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
  readout := some (realize sig (fun _ n p => valuation p n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg",
        "body"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PowerProduct

namespace Divisibility

private abbrev Params := Omega.Nat

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => Omega.Nat)

private def actual : Realization sig :=
  realize sig (fun _ n p => valuation p n)
    (fun e => nomatch e)

/-- Every exponent in the first number is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {a b : Omega.Nat} (_ : Omega.Nat.lt Omega.Nat.zero a)
    (_ : Omega.Nat.lt Omega.Nat.zero b),
    Omega.And
      (Omega.Iff (Omega.Arithmetic.Dvd a b)
        (∀ p, IsPrime p → Omega.Nat.le (R.readout () a p) (valuation p b)))
      (Omega.Iff (Omega.Eq a b)
        (∀ p, IsPrime p → Omega.Eq (valuation p a) (valuation p b)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨k, hk⟩ := (h (a := 2) (b := 1) (Nat.succ_pos 1) (Nat.succ_pos 0)).1.2
    fun _ _ => Nat.zero_le _
  have : 1 = 2 * k := hk
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨2, 3, 2, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @exponents_decide_divisibility) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exponents_decide_divisibility, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponents_decide_divisibility) (Realization sig) Unit Unit where
  unitName := .str ``exponents_decide_divisibility "audit"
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
  readout := some (realize sig (fun _ n p => valuation p n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Divisibility

end

end Reg.D5.S3.Factorization.PrimeExponents.PrimePowerDecomposition
