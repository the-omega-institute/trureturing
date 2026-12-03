import D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The first exponent is the state and the observation has no parameter.
The readout observes the rational power on the left of the source equation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82

open _root_.D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ a => (5 : ℚ) ^ a) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a y : ℕ, 0 < a → 0 < y → Odd y →
    (R.readout () () a = (3 : ℚ) ^ y - (2 : ℚ) ^ ((y : ℤ) - 2) ↔
      a = 2 ∧ y = 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := (h 2 3 (by decide) (by decide) ⟨1, rfl⟩).mpr ⟨rfl, rfl⟩
  change (0 : ℚ) = (3 : ℚ) ^ (3 : ℕ) - (2 : ℚ) ^ ((3 : ℤ) - 2) at bad
  norm_num at bad

def family : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), 1, 2, ?_⟩
    change (5 : ℚ) ^ (1 : ℕ) ≠ (5 : ℚ) ^ (2 : ℕ)
    norm_num

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => (5 : ℚ) ^ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
    definition := some {
      owner := `D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
      name := `D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.ExponentialDiophantine.TiebekabeProblem82
