import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The normalization readout in the prime-square mixing law. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev normalization : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization normalization :=
  realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e)

private def rejected : Realization normalization :=
  realize normalization (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev squareArena : Arena where
  signature := normalization
  Law R := ∀ {p : ℕ}, p.Prime → Odd p →
    let N := p ^ 2 - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = R.readout () () (N : ℝ)

private theorem square_rejected_fails : ¬ squareArena.Law rejected := by
  intro h
  obtain ⟨k, t, w, _, _, _, _, hw, _, hmix⟩ :=
    h (p := 3) (by decide) (by decide)
  have hv : (∑ j : Fin k, w j * mixingMatrix 8 (t j) 0 0) = -1 := hmix (0 : Fin 8) (0 : Fin 8)
  have hn : 0 ≤ ∑ j : Fin k, w j * mixingMatrix 8 (t j) 0 0 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _)
  linarith

def squareNormalizationFamily : Registration squareArena (type_of% @PrimeSquareMixing.prime_square) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@PrimeSquareMixing.prime_square, rejected, square_rejected_fails⟩
  sensitivity := sensitivity _ _ _ square_rejected_fails
  dependence := by
    intro _
    refine ⟨(), 8, 24, ?_⟩
    change (1 : ℝ) / 8 ≠ 1 / 24
    norm_num

def squareNormalizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@PrimeSquareMixing.prime_square) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``PrimeSquareMixing.prime_square "__information_unit"
  realizationName := ``squareNormalizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source squareArena ⟨squareNormalizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg",
        "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimeSquareMixing
