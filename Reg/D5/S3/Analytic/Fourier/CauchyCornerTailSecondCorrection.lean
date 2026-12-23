import D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The square-root normalization in the distant Cauchy tail correction. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail (tailKernel)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection (cauchy_corner_far_tail_second_correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection

local notation "vol" => (volume : Measure ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a m N : ℝ), 0 < a → 0 < m → 0 < N → Real.sqrt (a ^ 2 + m ^ 2) / N ≤ 1 / 8 →
    ∃ (hK : MemLp (tailKernel a m (Ioi N)) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK)),
      |traceNorm (integralKernelOp vol (tailKernel a m (Ioi N)) hK) hT /
          R.readout () () (m / N) - (1 - m / (6 * N) + (3 * m ^ 2 / 40 - a ^ 2 / 6) / N ^ 2)| ≤
          5 * (Real.sqrt (a ^ 2 + m ^ 2) / N) ^ 3

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro h
  let δ := Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) / 16
  have hδ : δ ≤ 1 / 8 := by
    dsimp [δ]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have he : 5 * δ ^ 3 ≤ 5 * (1 / 8 : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀ hδ 3) (by norm_num)
  obtain ⟨hK, hT, hactual⟩ := cauchy_corner_far_tail_second_correction 1 1 16
    (by norm_num) (by norm_num) (by norm_num) hδ
  obtain ⟨_, _, hshift⟩ := h 1 1 16 (by norm_num) (by norm_num) (by norm_num) hδ
  let n := traceNorm (integralKernelOp vol (tailKernel 1 1 (Ioi 16)) hK) hT
  change |n / (Real.sqrt (1 / 16) + 1) -
    (1 - 1 / (6 * 16) + (3 * 1 ^ 2 / 40 - 1 ^ 2 / 6) / 16 ^ 2)| ≤ 5 * δ ^ 3 at hshift
  change |n / Real.sqrt (1 / 16) -
    (1 - 1 / (6 * 16) + (3 * 1 ^ 2 / 40 - 1 ^ 2 / 6) / 16 ^ 2)| ≤ 5 * δ ^ 3 at hactual
  have hroot : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hroot, abs_le] at hshift hactual
  norm_num at hshift hactual he
  linarith only [hactual.2, hshift.1, he]

def family : Registration arena (type_of% cauchy_corner_far_tail_second_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_far_tail_second_correction, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_far_tail_second_correction (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection.cauchy_corner_far_tail_second_correction.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "fn", "arg", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailSecondCorrection
