import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Audit of the complete divisor jumps on finite prime support. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.BalazardReciprocalCells
open _root_.D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness
open LeanInformationAudit
open scoped BigOperators

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ)

private def energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑' m : ℕ, ‖jumpReadout N c (m + 1)‖ ^ 2

private def unitVector : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (fun _ => 1)

def actual : Realization signature :=
  realize signature (fun _ N c => energy N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (primes : Finset ℕ), (∀ p ∈ primes, Nat.Prime p) →
    IsGreatest { a : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)),
      (∀ i, c i ≠ 0 → (i.val + 1).primeFactors ⊆ primes) →
      a * (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖^2) ≤ R.readout () N c }
      ((Real.pi^2 / 6) * (∏ p ∈ primes, (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p)))

private theorem unit_support (i : Fin 1) :
    (i.val + 1).primeFactors ⊆ (∅ : Finset ℕ) := by
  fin_cases i
  simp

private theorem unit_coefficient_energy :
    (∑ i : Fin 1, ‖unitVector i / ((i.val + 1 : ℕ) : ℂ)‖^2) = 1 := by
  norm_num [unitVector, Fin.sum_univ_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hle := (h ∅ (by simp)).1 1 unitVector (fun i _ => unit_support i)
  change ((Real.pi^2 / 6) *
      (∏ p ∈ (∅ : Finset ℕ), (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p))) *
      (∑ i : Fin 1, ‖unitVector i / ((i.val + 1 : ℕ) : ℂ)‖^2) ≤ 0 at hle
  rw [unit_coefficient_energy, Finset.prod_empty, mul_one, mul_one] at hle
  exact (not_le_of_gt (by positivity : 0 < Real.pi ^ 2 / 6)) hle

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, unitVector, ?_⟩
  change energy 1 0 ≠ energy 1 unitVector
  have hle := (smooth_jump_lower_optimal ∅ (by simp)).1 1 unitVector
    (fun i _ => unit_support i)
  change ((Real.pi^2 / 6) *
      (∏ p ∈ (∅ : Finset ℕ), (1 - (1 : ℝ) / p) / (1 + (1 : ℝ) / p))) *
      (∑ i : Fin 1, ‖unitVector i / ((i.val + 1 : ℕ) : ℂ)‖^2) ≤ energy 1 unitVector at hle
  rw [unit_coefficient_energy, Finset.prod_empty, mul_one, mul_one] at hle
  have hpos := lt_of_lt_of_le (by positivity : 0 < Real.pi ^ 2 / 6) hle
  have hz : energy 1 0 = 0 := by simp [energy, jumpReadout]
  rw [hz]
  exact ne_of_lt hpos

def family : Registration arena (type_of% @smooth_jump_lower_optimal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@smooth_jump_lower_optimal, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@smooth_jump_lower_optimal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness.smooth_jump_lower_optimal.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => energy N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body",
        "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanSmoothJumpSharpness
