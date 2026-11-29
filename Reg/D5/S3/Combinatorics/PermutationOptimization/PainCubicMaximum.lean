import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum

namespace Reg.D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum

open _root_.D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun n => Equiv.Perm (Fin n)) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ p => score p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    (n = 1 → ∀ p : Equiv.Perm (Fin n), R.readout () n p = 0) ∧
    (2 ≤ n → ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧
      ∃ p : Equiv.Perm (Fin n), IsShiftReverse s p ∧
        ∀ q : Equiv.Perm (Fin n), R.readout () n q ≤ R.readout () n p) ∧
    (3 ≤ n → ∀ p : Equiv.Perm (Fin n),
      (∀ q : Equiv.Perm (Fin n), R.readout () n q ≤ R.readout () n p) →
        ∃ s : ℕ, 1 ≤ s ∧ 3 * s ≤ n + 1 ∧ IsShiftReverse s p)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hf := (h 1).1 rfl (Equiv.refl (Fin 1))
  change (1 : ℤ) = 0 at hf
  exact (by decide : (1 : ℤ) ≠ 0) hf

private def cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem actual_changes : score (Equiv.refl (Fin 3)) ≠ score cycle := by decide

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := fun _ => ⟨3, Equiv.refl (Fin 3), cycle, actual_changes⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => score p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "fn", "arg", "body", "body", "fn", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "fn", "arg", "body", "arg", "body", "arg", "arg",
          "arg", "body", "arg", "body", "fn", "arg"]
        stateBinder := 4, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "fn", "arg", "body", "arg", "body", "arg", "arg",
          "arg", "body", "arg", "body", "arg"]
        stateBinder := 3, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "arg", "body", "body", "domain", "body", "fn", "arg"]
        stateBinder := 3, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "arg", "body", "body", "domain", "body", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none,
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.PermutationOptimization.PainCubicMaximum
