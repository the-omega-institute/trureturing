import D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.PrimeExponents.SmallPrimes
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the value of a ledger and of the exponent of a prime in a ratio. The rejected
realizations give every ledger the value one and every prime the exponent zero. The ratios two and
one half refute them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Factorization.PrimeExponents.PositiveRatioLedger

open _root_.D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio)
open Omega.Arithmetic (IsPrime NatList PrimeLedger ratioValuation primePowerProduct)
open _root_.Reg.Support.PrimeExponents.SmallPrimes

noncomputable section

/-- The ledger with exponent one at the prime two and zero at every other prime. -/
private def twoLedger : PrimeLedger where
  exponent p := if p = 2 then 1 else 0
  bound := 3
  vanishes p _ h := ite_eq_right (by
    rintro rfl
    exact absurd (show 3 ≤ 2 from h) (by decide))

private theorem twoLedger_cover (p : ℕ) (h : ¬ twoLedger.exponent p = 0) :
    NatList.Mem p onlyTwo := by
  by_cases e : p = 2
  · exact .inl e
  · exact (h (ite_eq_right e)).elim

private theorem two_value : FiniteRatio.Equivalent twoLedger.value (FiniteRatio.ofNat 2) :=
  ((ledgers_have_finite_support.2 twoLedger).2 onlyTwo all_prime all_distinct
    fun p _ => twoLedger_cover p).trans rfl

private theorem zero_value : FiniteRatio.Equivalent PrimeLedger.zero.value FiniteRatio.one := rfl

private theorem two_ne_one : ¬ FiniteRatio.Equivalent (FiniteRatio.ofNat 2) FiniteRatio.one := by
  intro h
  exact absurd (show (2 : ℤ) = 1 from h) (by decide)

namespace ValueIsomorphism

private abbrev Params := Unit

private abbrev sig : Signature :=
  signature Params (fun _ => PrimeLedger)
    (fun _ => PrimeLedger.PositiveRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ a => ⟨a.value, a.value_pos⟩)
    (fun e => nomatch e)

/-- Every ledger gets the value one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => ⟨FiniteRatio.one, FiniteRatio.zero_lt_one⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := Omega.And PrimeLedger.group.Laws
    (Omega.And PrimeLedger.positiveRatioGroup.Laws
      (PrimeLedger.group.IsIso PrimeLedger.positiveRatioGroup
        (R.readout () ()) (fun x => PrimeLedger.ofRatio x.ratio)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have g := h.2.2.2.2.2 ⟨FiniteRatio.ofNat 2, FiniteRatio.ofNat_pos (Nat.succ_pos 1)⟩
  exact absurd (show (1 : ℤ) = 2 from g) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), twoLedger, PrimeLedger.zero, fun h => ?_⟩
  have g : twoLedger.value = PrimeLedger.zero.value := congrArg PrimeLedger.PositiveRatio.ratio h
  exact two_ne_one (two_value.symm.trans (g ▸ zero_value))

def source : Registration arena (type_of% @value_is_group_isomorphism) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@value_is_group_isomorphism, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@value_is_group_isomorphism) (Realization sig) Unit Unit where
  unitName := .str ``value_is_group_isomorphism "audit"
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
  readout := some (realize sig (fun _ _ a => ⟨a.value, a.value_pos⟩)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ValueIsomorphism

namespace FiniteSupport

private abbrev Params := Unit

private abbrev sig : Signature :=
  signature Params (fun _ => PrimeLedger)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ a => a.value)
    (fun e => nomatch e)

/-- Every ledger gets the value one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.one) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := Omega.And
      (∀ (e : Omega.Nat → Omega.Int) (s : NatList),
        (∀ p, IsPrime p → Omega.Not (Omega.Eq (e p) Omega.Int.zero) → NatList.Mem p s) →
          Omega.Exists (fun a : PrimeLedger => Omega.Eq a.exponent e))
      (∀ a : PrimeLedger, Omega.And
        (Omega.Exists (fun s : NatList => Omega.And (∀ p, NatList.Mem p s → IsPrime p)
          (Omega.And (NatList.Distinct s)
            (∀ p, IsPrime p → Omega.Not (Omega.Eq (a.exponent p) Omega.Int.zero) →
              NatList.Mem p s))))
        (∀ s : NatList, (∀ p, NatList.Mem p s → IsPrime p) → NatList.Distinct s →
          (∀ p, IsPrime p → Omega.Not (Omega.Eq (a.exponent p) Omega.Int.zero) →
            NatList.Mem p s) →
          FiniteRatio.Equivalent (R.readout () () a) (primePowerProduct a.exponent s)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have g := (h.2 twoLedger).2 onlyTwo all_prime all_distinct fun p _ => twoLedger_cover p
  exact absurd (show (1 : ℤ) = 2 from g) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), twoLedger, PrimeLedger.zero, fun h => ?_⟩
  have g : twoLedger.value = PrimeLedger.zero.value := h
  exact two_ne_one (two_value.symm.trans (g ▸ zero_value))

def source : Registration arena (type_of% @ledgers_have_finite_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ledgers_have_finite_support, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ledgers_have_finite_support) (Realization sig) Unit Unit where
  unitName := .str ``ledgers_have_finite_support "audit"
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
  readout := some (realize sig (fun _ _ a => a.value)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteSupport

namespace Integrality

private abbrev Params := FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => Omega.Int)

private def actual : Realization sig :=
  realize sig (fun _ x p => ratioValuation p x)
    (fun e => nomatch e)

/-- Every exponent is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {x : FiniteRatio} (_ : FiniteRatio.Lt FiniteRatio.zero x),
    Omega.Iff
      (Omega.Exists (fun n : Omega.Nat => FiniteRatio.Equivalent x (FiniteRatio.ofNat n)))
      (∀ p, IsPrime p → Omega.Int.NonNeg (R.readout () x p))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨n, hn⟩ := (h (x := (FiniteRatio.ofNat 2).inv) (FiniteRatio.inv_pos_iff.2 (FiniteRatio.ofNat_pos (Nat.succ_pos 1)))).2 fun _ _ => .mk 0
  have : (1 : ℤ) = n * 2 := hn
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨FiniteRatio.ofNat 2, 2, 3, fun h => absurd (show (1 : ℤ) = 0 from h) (by decide)⟩

def source : Registration arena (type_of% @natural_iff_exponents_nonnegative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@natural_iff_exponents_nonnegative, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natural_iff_exponents_nonnegative) (Realization sig) Unit Unit where
  unitName := .str ``natural_iff_exponents_nonnegative "audit"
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
  readout := some (realize sig (fun _ x p => ratioValuation p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Integrality

end

end Reg.D5.S3.Factorization.PrimeExponents.PositiveRatioLedger
