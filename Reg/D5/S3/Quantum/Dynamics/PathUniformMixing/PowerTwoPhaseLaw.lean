import D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The middle mode in the finite cyclic phase law. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit PowerTwoPhaseLaw
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev centerSignature : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev centerReadout : Unit → Unit → ℕ → ℕ := fun _ _ q => q / 2

private def actual : Realization centerSignature :=
  realize centerSignature centerReadout (fun e => nomatch e)

private def rejected : Realization centerSignature :=
  realize centerSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := centerSignature
  Law R := ∀ {a m : ℕ} [NeZero m], 2 ≤ a → 2 * (2 ^ a - 1 - 1) < m →
    ∀ {stretch : ℝ}, 1 < stretch →
    stretch < ((2 ^ a - 1 : ℕ) : ℝ) / (((2 ^ a - 1 : ℕ) : ℝ) - 1) →
    let q : ℕ := 2 ^ a
    let n := q - 1
    let w : ZMod m → ℝ := weight ((n - 1) / 2) (stretch / n)
    (∀ x, 0 < w x) ∧ (∑ x, w x) = 1 ∧
      (∀ (x : ZMod m) (r : Fin n), r.val + 1 = R.readout () () q → phase q x r = 0) ∧
      (∀ (x : ZMod m) (r : Fin n), phase q x r.rev = -phase q x r) ∧
      (∀ (x : ZMod m) (r : Fin n),
        Complex.exp ((phase q x r.rev : ℂ) * Complex.I) =
          conj (Complex.exp ((phase q x r : ℂ) * Complex.I))) ∧
      (∀ r s : Fin n,
        (∑ x, w x * Real.cos (phase q x r - phase q x s)) =
          if r = s then 1 else stretch * targetMoment r s)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hc := (h (a := 2) (m := 5) (by decide) (by decide) (stretch := (5 : ℝ) / 4)
    (by norm_num) (by norm_num)).2.2.1 (1 : ZMod 5) (0 : Fin 3) (by decide)
  change phase 4 (1 : ZMod 5) (0 : Fin 3) = 0 at hc
  unfold phase coefficient sampleAngle at hc
  rw [show (1 : ZMod 5).val = 1 from by decide] at hc
  norm_num at hc

def centerFamily : Registration arena (type_of% @power_two_phase_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_two_phase_law, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨(), 4, 8, ?_⟩
    change (2 : ℕ) ≠ 4
    decide

def centerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_two_phase_law) (Realization centerSignature) Unit Unit where
  unitName := Lean.Name.str ``power_two_phase_law "__information_unit"
  realizationName := ``centerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨centerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize centerSignature centerReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "fn", "arg", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw
