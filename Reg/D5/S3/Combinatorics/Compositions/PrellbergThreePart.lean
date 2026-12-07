import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergThreePart
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The generating polynomial as a source-bound observation of the total. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergThreePart

open _root_.D5.S3.Combinatorics.Compositions.PrellbergThreePart
open _root_.D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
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
  Law r := ∀ (n : ℕ), 6 ≤ n → 3 ∣ n →
    (1 + X + X ^ 2) * r.readout () () n =
      gauss (n - 1) 2 * (1 + X ^ (n + 1) + X ^ (2 * (n + 1)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h6 := h 6 (by decide) (by decide)
  change (1 + X + X ^ 2) * (0 : ℤ[X]) = _ at h6
  have he := congrArg (eval (1 : ℤ)) h6
  norm_num [gauss, eval_mul, eval_add, eval_pow] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 6, 9, ?_⟩
  change compositionPolynomial 6 ≠ compositionPolynomial 9
  intro h
  have h6 := congrArg (eval (1 : ℤ)) (composition_identity 6 (by decide) (by decide))
  have h9 := congrArg (eval (1 : ℤ)) (composition_identity 9 (by decide) (by decide))
  rw [h] at h6
  norm_num [gauss, eval_mul, eval_add, eval_pow] at h6 h9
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
    `D5.S3.Combinatorics.Compositions.PrellbergThreePart.composition_identity.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergThreePart.sourceRegistration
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
    owner := `D5.S3.Combinatorics.Compositions.PrellbergThreePart
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergThreePart
