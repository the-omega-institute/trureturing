import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Robin.AllSupport.PressureTail
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Robin.AllSupport.PressureTail

open _root_.D5.S3.Arith.Robin.AllSupport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Real

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => primeCost x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ _ x => -thetaTail x - centeredPressure x + 1)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x : ℝ}, 10000 ≤ x →
    R.readout () () x ≤ -thetaTail x - centeredPressure x ∧
      -thetaTail x - centeredPressure x ≤ 6 / sqrt x + 4 / x

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hb := (h (x := 10000) le_rfl).1
  change -thetaTail 10000 - centeredPressure 10000 + 1 ≤
    -thetaTail 10000 - centeredPressure 10000 at hb
  linarith only [hb]

def family : Registration arena (type_of% @centered_pressure_tail_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_pressure_tail_bounds, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    cases i
    refine ⟨(), 2, 4, ?_⟩
    change primeCost 2 ≠ primeCost 4
    have h1 : Nat.primesLE 1 = ∅ := by decide
    have h2 : Nat.primesLE 2 = {2} := by decide
    have hc1 : ⌊(2 : ℝ) / 2⌋₊ = 1 := by norm_num
    have hc2 : ⌊(4 : ℝ) / 2⌋₊ = 2 := by norm_num
    rw [primeCost, primeCost, hc1, hc2, h1, h2, Finset.sum_empty, Finset.sum_singleton]
    have hprice : 0 < primePrice 4 2 := by
      unfold primePrice
      positivity
    exact ne_of_lt (lt_min hprice (by norm_num))

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_pressure_tail_bounds) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Robin.AllSupport.centered_pressure_tail_bounds.__information_unit
  realizationName := `Reg.D5.S3.Arith.Robin.AllSupport.PressureTail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => primeCost x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Robin.AllSupport.PressureTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Robin.AllSupport.PressureTail
