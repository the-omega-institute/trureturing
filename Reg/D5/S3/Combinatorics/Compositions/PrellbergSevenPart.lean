import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergSevenPart
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The generating polynomial as a source-bound observation of the total. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergSevenPart

open _root_.D5.S3.Combinatorics.Compositions.PrellbergSevenPart
open _root_.D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPart (series)
open Polynomial

noncomputable section

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature (fun _ _ n => compositionPolynomial n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ), 14 ≤ n → 7 ∣ n →
    (series 7 1 * r.readout () () n = gauss (n - 1) 6 * series 7 (n + 1)) ∧
      series 7 1 ≠ 0

private theorem gauss_eval_one (n k : ℕ) : (gauss n k).eval 1 = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [gauss]
  | succ n ih =>
    cases k with
    | zero => simp [gauss]
    | succ k =>
      simp [gauss, eval_mul, eval_add, eval_pow, ih, Nat.choose_succ_succ, add_comm]

private theorem eval_series (d : ℕ) : (series 7 d).eval 1 = 7 := by
  simp [series, eval_finsetSum, Fin.sum_univ_succ]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h14 := (h 14 (by decide) (by decide)).1
  change series 7 1 * (0 : ℤ[X]) = _ at h14
  have he := congrArg (eval (1 : ℤ)) h14
  norm_num [eval_mul, eval_series, gauss_eval_one, Nat.choose] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 14, 21, ?_⟩
  change compositionPolynomial 14 ≠ compositionPolynomial 21
  intro h
  have h14 := congrArg (eval (1 : ℤ)) (composition_identity 14 (by decide) (by decide)).1
  have h21 := congrArg (eval (1 : ℤ)) (composition_identity 21 (by decide) (by decide)).1
  rw [h] at h14
  norm_num [eval_mul, eval_series, gauss_eval_one, Nat.choose] at h14 h21
  omega

def sourceRegistration : Registration arena (type_of% @composition_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composition_identity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@composition_identity) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergSevenPart.composition_identity.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergSevenPart.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => compositionPolynomial n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergSevenPart
    definition := none
    coordinates := #[]
    readouts := #[{
      path :=  #["body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergSevenPart
