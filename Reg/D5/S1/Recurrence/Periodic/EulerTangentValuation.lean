import D5.S1.Recurrence.Periodic.EulerTangentValuation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S1.Recurrence.Periodic.EulerTangentValuation

open _root_.D5.S1.Recurrence.Periodic.EulerTangentValuation
open _root_.D5.S1.Recurrence.Periodic.EulerUpDownSource (E)
open _root_.D5.S1.Recurrence.Periodic.EulerSecantBridge (boundary_values)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature := realize signature (fun _ _ k => E k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ k => if k = 3 then 1 else E k) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ k : ℕ, Odd k → padicValNat 2 (r.readout () () k) = k - padicValNat 2 (k + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hThree := h 3 ⟨1, rfl⟩
  change padicValNat 2 1 = 3 - padicValNat 2 4 at hThree
  have hFour : padicValNat 2 4 = 2 := by
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact padicValNat.prime_pow (p := 2) 2
  rw [hFour, padicValNat_one_right] at hThree
  norm_num at hThree

def family : Registration arena (type_of% (@tangent_valuation_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tangent_valuation_exact, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), 1, 3, ?_⟩
    change E 1 ≠ E 3
    rw [boundary_values.2.1, boundary_values.2.2.2.1]
    decide

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tangent_valuation_exact) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Periodic.EulerTangentValuation.tangent_valuation_exact.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Periodic.EulerTangentValuation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => E k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Periodic.EulerTangentValuation,
    definition := none,
    coordinates := #[],
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"],
      stateBinder := 0,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]

example : padicValNat 2 (E 1) = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [show (1 : ℕ) + 1 = 2 by rfl, padicValNat_self, Nat.sub_self] using
    tangent_valuation_exact 1 ⟨0, rfl⟩

end Reg.D5.S1.Recurrence.Periodic.EulerTangentValuation
