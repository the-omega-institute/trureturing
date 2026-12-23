import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The generating polynomial as a source-bound observation of the total. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck

open _root_.D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
open _root_.D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPart (series)
open Polynomial

noncomputable section

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ[X])

private theorem gauss_eval₁ : (gauss 13 1).eval 1 = 13 := by
  norm_num [gauss, eval_add, eval_mul, eval_pow]

private theorem gauss_eval₂ : (gauss 13 2).eval 1 = 78 := by
  norm_num [gauss, eval_add, eval_mul, eval_pow]

namespace RawRank

/-- The local polynomial is observed at the chosen occupancy. -/
def actual : Realization signature :=
  realize signature (fun _ _ k => rawPolynomial k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (k : ℕ), 1 ≤ k → k ≤ 12 →
    r.readout () () k = gauss 13 k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg (eval (1 : ℤ)) (h 1 (by decide) (by decide))
  change (0 : ℤ[X]).eval 1 = (gauss 13 1).eval 1 at he
  norm_num [gauss_eval₁] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 1, 2, ?_⟩
  change rawPolynomial 1 ≠ rawPolynomial 2
  intro h
  have hp : gauss 13 1 = gauss 13 2 := by
    rw [← raw_weight_sum 1 (by decide) (by decide), ← raw_weight_sum 2 (by decide) (by decide), h]
  have he := congrArg (eval (1 : ℤ)) hp
  norm_num [gauss_eval₁, gauss_eval₂] at he

def sourceRegistration : Registration arena (type_of% @raw_weight_sum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_weight_sum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@raw_weight_sum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck.raw_weight_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck.RawRank.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => rawPolynomial k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RawRank

namespace DyckWeight

/-- The local polynomial is observed at the chosen occupancy. -/
def actual : Realization signature :=
  realize signature (fun _ _ k => dyckPolynomial k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (k : ℕ), 1 ≤ k → k ≤ 12 →
    r.readout () () k * series 13 1 = gauss 13 k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg (eval (1 : ℤ)) (h 1 (by decide) (by decide))
  change (0 * series 13 1 : ℤ[X]).eval 1 = (gauss 13 1).eval 1 at he
  norm_num [gauss_eval₁] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 1, 2, ?_⟩
  change dyckPolynomial 1 ≠ dyckPolynomial 2
  intro h
  have hp : gauss 13 1 = gauss 13 2 := by
    rw [← dyck_weight_sum 1 (by decide) (by decide), ← dyck_weight_sum 2 (by decide) (by decide), h]
  have he := congrArg (eval (1 : ℤ)) hp
  norm_num [gauss_eval₁, gauss_eval₂] at he

def sourceRegistration : Registration arena (type_of% @dyck_weight_sum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dyck_weight_sum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dyck_weight_sum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck.dyck_weight_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck.DyckWeight.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => dyckPolynomial k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DyckWeight

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergThirteenPartDyck
