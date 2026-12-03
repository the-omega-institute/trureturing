import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Robin.AllSupport.PressureInventory
import Reg.Support.SingleDependentReadout

/-! The pressure identity detects removal of the activation weight in the inventory tail. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Robin.AllSupport.PressureInventory

open Set MeasureTheory Real
open _root_.D5.S3.Arith.Robin.AllSupport
open _root_.D5.S3.Arith.Robin.ActualTwoPriceDefect (clock weight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ t => weight t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x : ℝ}, 2 ≤ x →
    IntegrableOn (fun t => (clock t - Chebyshev.theta t) * weight t) (Ioi x) ∧
      centeredPressure x + thetaTail x =
        -(∫ t in Ioi x, (clock t - Chebyshev.theta t) * R.readout () () t)

private theorem primeCost_pos_at_10000 : 0 < primeCost 10000 := by
  have hx : 0 < (10000 : ℝ) * log 10000 :=
    mul_pos (by norm_num) (log_pos (by norm_num))
  unfold primeCost
  apply Finset.sum_pos'
  · intro p hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    exact le_min (div_nonneg (log_nonneg hp1) hx.le) (sq_nonneg _)
  · refine ⟨2, Nat.mem_primesLE.mpr ⟨?_, Nat.prime_two⟩, ?_⟩
    · norm_num
    · exact lt_min (div_pos (log_pos (by norm_num)) hx) (by positivity)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have heq := (h (x := 10000) (by norm_num)).2
  change centeredPressure 10000 + thetaTail 10000 =
    -(∫ t in Ioi (10000 : ℝ), (clock t - Chebyshev.theta t) * 0) at heq
  simp only [mul_zero, integral_zero, neg_zero] at heq
  have hb := (centered_pressure_tail_bounds (x := 10000) le_rfl).1
  linarith only [heq, hb, primeCost_pos_at_10000]

def family : Registration arena (type_of% @pressure_eq_theta_and_inventory_tails) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pressure_eq_theta_and_inventory_tails, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), 1, 2, ?_⟩
    change weight 1 ≠ weight 2
    have h₁ : weight 1 = 0 := by simp [weight]
    have h₂ : 0 < weight 2 := by
      have hl := log_pos (by norm_num : (1 : ℝ) < 2)
      unfold weight
      positivity
    rw [h₁]
    exact ne_of_lt h₂

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pressure_eq_theta_and_inventory_tails) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Arith.Robin.AllSupport.pressure_eq_theta_and_inventory_tails.__information_unit
  realizationName := `Reg.D5.S3.Arith.Robin.AllSupport.PressureInventory.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => weight t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Robin.AllSupport.PressureInventory
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The weight in the right-hand integral, with its integration variable as state.
      path := #["body", "body", "arg", "arg", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Arith.Robin.AllSupport.PressureInventory
