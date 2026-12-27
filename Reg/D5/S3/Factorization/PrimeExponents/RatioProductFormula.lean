import D5.S3.Factorization.PrimeExponents.RatioProductFormula
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.PrimeExponents.SmallPrimes
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the p-adic size of a ratio. The rejected realizations replace every size by one
fixed value. The ratio two and the absence of a finite list of all primes refute them. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Factorization.PrimeExponents.RatioProductFormula

open _root_.D5.S3.Factorization.PrimeExponents.RatioProductFormula
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio)
open Omega.Arithmetic (IsPrime NatList padicNorm ratioProd)
open _root_.Reg.Support.PrimeExponents.SmallPrimes

noncomputable section

private abbrev two : FiniteRatio := FiniteRatio.ofNat 2

private theorem two_ne_zero : ¬ FiniteRatio.Equivalent two FiniteRatio.zero := by
  intro h
  have : (2 : ℤ) = 0 := h
  omega

private theorem size_ne_one : padicNorm 2 two ≠ FiniteRatio.one := by
  intro h
  exact absurd (congrArg FiniteRatio.denPred h) (by decide)

namespace FiniteSupport

private abbrev Params := FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ x p => padicNorm p x)
    (fun e => nomatch e)

/-- Every size is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {x : FiniteRatio} (_ : Omega.Not (FiniteRatio.Equivalent x FiniteRatio.zero)),
    Omega.Exists (fun s : NatList => Omega.And (NatList.Distinct s)
      (∀ p, Omega.Iff (NatList.Mem p s) (Omega.And (IsPrime p)
        (Omega.Not (FiniteRatio.Equivalent (R.readout () x p) FiniteRatio.one)))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨s, _, all⟩ := h two_ne_zero
  have positive := Omega.Arithmetic.NatList.prod_pos (s := s)
    fun p hp => Nat.lt_of_succ_lt ((all p).1 hp).1.1
  obtain ⟨p, prime, _, outside⟩ := Omega.Arithmetic.prime_escape s positive
  exact outside ((all p).2 ⟨prime, fun h => absurd (show (0 : ℤ) = 1 from h) (by decide)⟩)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨two, 2, 3, size_ne_one⟩

def source : Registration arena (type_of% @finitely_many_sizes_differ_from_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finitely_many_sizes_differ_from_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finitely_many_sizes_differ_from_one) (Realization sig) Unit Unit where
  unitName := .str ``finitely_many_sizes_differ_from_one "audit"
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
  readout := some (realize sig (fun _ x p => padicNorm p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.RatioProductFormula
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteSupport

namespace ProductFormula

private abbrev Params := FiniteRatio

private abbrev sig : Signature :=
  signature Params (fun _ => Omega.Nat)
    (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ x p => padicNorm p x)
    (fun e => nomatch e)

/-- Every size in the product is replaced by one. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => FiniteRatio.one) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {x : FiniteRatio} (_ : Omega.Not (FiniteRatio.Equivalent x FiniteRatio.zero))
    {s : NatList} (_ : ∀ p, NatList.Mem p s → IsPrime p) (_ : NatList.Distinct s),
    Omega.Iff
      (FiniteRatio.Equivalent (x.abs.mul (ratioProd (fun p => R.readout () x p) s))
        FiniteRatio.one)
      (∀ p, IsPrime p → Omega.Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one) →
        NatList.Mem p s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have g := (h two_ne_zero all_prime all_distinct).2
    ((product_is_one_iff_list_covers two_ne_zero all_prime all_distinct).1 rfl)
  exact absurd (show (2 : ℤ) = 1 from g) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨two, 2, 3, size_ne_one⟩

def source : Registration arena (type_of% @product_is_one_iff_list_covers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_is_one_iff_list_covers, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_is_one_iff_list_covers) (Realization sig) Unit Unit where
  unitName := .str ``product_is_one_iff_list_covers "audit"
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
  readout := some (realize sig (fun _ x p => padicNorm p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PrimeExponents.RatioProductFormula
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn",
        "arg", "body"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductFormula

end

end Reg.D5.S3.Factorization.PrimeExponents.RatioProductFormula
