import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation

/-! The source readout is the same von Mangoldt function at natural arguments. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation
open Finset
open scoped ArithmeticFunction.vonMangoldt

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => Λ n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n N : ℕ), 2 ≤ n →
    0 ≤ (∑ m ∈ Icc 2 N, R.readout () () (n * m) / (m : ℝ)) ∧
    (∑ m ∈ Icc 2 N, R.readout () () (n * m) / (m : ℝ)) ≤ R.readout () () n ∧
    (∑ d ∈ n.divisors.erase n, R.readout () () d) +
      (∑ m ∈ Icc 2 N, R.readout () () (n * m) / (m : ℝ)) ≤ Real.log n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := (h 2 2 (by norm_num)).1
  norm_num [rejected, realize] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change Λ 2 ≠ Λ 3
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  exact ne_of_lt (Real.log_lt_log (by norm_num) (by norm_num))

def family : Registration arena (type_of% @opposite_arm_charge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨opposite_arm_charge, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@opposite_arm_charge) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation.opposite_arm_charge.__information_unit
  realizationName := `Reg.D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => Λ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Weil.Separator.NativePrimeRows.MangoldtCancellation
