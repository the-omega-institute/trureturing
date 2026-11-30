import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPowerHalfline
import Mathlib.Tactic.NormNum

/-! Audit of the actual positive-half-line synthesis energy. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open _root_.D5.S3.Observer.Hilbert.NymanPowerHalfline
open LeanInformationAudit
open scoped BigOperators

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {N p : ℕ}, 2 ≤ p → ∀ c : EuclideanSpace ℂ (Fin N),
    (∀ i, c i ≠ 0 → ∃ a : ℕ, i.val + 1 = p ^ a) →
    (1 / 182 : ℝ) * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤
      R.readout () N c

private def unitVector : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => 1)

private theorem unit_support (i : Fin 1) : ∃ a : ℕ, i.val + 1 = 2 ^ a := by
  refine ⟨0, ?_⟩
  fin_cases i
  rfl

private theorem unit_coefficient_energy :
    (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) = 1 := by
  norm_num [unitVector, Fin.sum_univ_one]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hle := h (N := 1) (p := 2) (by decide) unitVector (fun i _ => unit_support i)
  change (1 / 182 : ℝ) * (∑ i : Fin 1, ‖unitVector i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ 0 at hle
  rw [unit_coefficient_energy] at hle
  norm_num at hle

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, unitVector, ?_⟩
  change ‖synthesis 1 (0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 ≠ ‖synthesis 1 unitVector‖ ^ 2
  have hle := power_synthesis_lower (N := 1) (p := 2) (by decide) unitVector
    (fun i _ => unit_support i)
  rw [unit_coefficient_energy, mul_one] at hle
  simpa using (ne_of_lt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 182) hle))

def family : Registration arena (type_of% @power_synthesis_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_synthesis_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_synthesis_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanPowerHalfline.power_synthesis_lower.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanPowerHalfline
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline
