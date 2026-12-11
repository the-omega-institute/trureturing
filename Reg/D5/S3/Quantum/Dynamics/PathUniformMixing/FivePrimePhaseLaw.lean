import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! Source-bound observations of the finite phase construction. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexConjugate

noncomputable section
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments

private abbrev stretchBoundSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev stretchBoundReadout : Unit → Unit → ℝ → ℝ := fun _ _ => stretch

private def stretchBoundActual : Realization stretchBoundSignature :=
  realize stretchBoundSignature stretchBoundReadout (fun a => nomatch a)

private def stretchBoundBad : Realization stretchBoundSignature :=
  realize stretchBoundSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev stretchBoundArena : Arena where
  signature := stretchBoundSignature
  Law R := ∀ {b : ℕ} (_ : 6 ≤ b),
    let m := (5 * b + 2 : ℕ)
    (36 / 31 : ℝ) < R.readout () () m ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → Slot b → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a i, z a i ^ 11 = 1) ∧
        (∀ a r, (∏ u, z a (rowSlots r u)) = 1) ∧
        (∀ a j, (∏ u, z a (colSlots j u)) = 1) ∧
        (∀ i j, i ≠ j → (∑ a, (w a : ℂ) * (z a i * conj (z a j))) =
          (-stretch m / (2 * m) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0)

private theorem stretchBoundBad_fails : ¬ stretchBoundArena.Law stretchBoundBad := by
  intro h
  have h₀ := (h (b := 6) (by decide)).1
  change (36 / 31 : ℝ) < 0 at h₀
  norm_num at h₀

def stretchBoundFamily : Registration stretchBoundArena (type_of% @finite_five_prime_stretched_phase_law) where
  actual := stretchBoundActual
  bridge := Iff.rfl
  variation := ⟨@finite_five_prime_stretched_phase_law, stretchBoundBad, stretchBoundBad_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ stretchBoundActual stretchBoundBad stretchBoundBad_fails
  dependence := by
    intro _
    refine ⟨(), 32, 37, ?_⟩
    change stretch 32 ≠ stretch 37
    norm_num [stretch, normalizer, F0, F1, correction]

def stretchBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_five_prime_stretched_phase_law) (Realization stretchBoundSignature) Unit Unit where
  unitName := Lean.Name.str ``finite_five_prime_stretched_phase_law "__information_unit"
  realizationName := ``stretchBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨stretchBoundArena⟩
  objectArena := .source ⟨stretchBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source stretchBoundArena ⟨stretchBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stretchBoundSignature stretchBoundReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
