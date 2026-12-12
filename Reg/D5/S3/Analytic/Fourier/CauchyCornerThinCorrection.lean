import D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The determinant readout in the two-row Cauchy trace-norm identity. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection (traceNorm_sq_two_rows)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel (rankOneTrace)

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u v : Fin 2 → H), Orthonormal ℂ u →
      ‖rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1)‖ ^ 2 =
        (Matrix.gram ℂ v).trace.re + 2 * R.readout () () (Matrix.gram ℂ v).det.re

private theorem shifted_fails : ¬ arena.{u}.Law shifted := by
  intro h
  let b := EuclideanSpace.basisFun (ULift.{u} (Fin 2)) ℂ
  let rows := fun i : Fin 2 => b (ULift.up i)
  have hrows : Orthonormal ℂ rows := b.orthonormal.comp _ ULift.up_injective
  have h₁ := traceNorm_sq_two_rows rows 0 hrows
  have h₂ := h rows 0 hrows
  change _ = (Matrix.gram ℂ (0 : Fin 2 → _)).trace.re +
    2 * (Real.sqrt (Matrix.gram ℂ (0 : Fin 2 → _)).det.re + 1) at h₂
  linarith only [h₁, h₂]

def family : Registration arena.{u} (type_of% @traceNorm_sq_two_rows.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@traceNorm_sq_two_rows, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@traceNorm_sq_two_rows.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinCorrection.traceNorm_sq_two_rows.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection.family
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
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
  (cauchy_corner_thin_correction)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set

local notation "vol" => (volume : Measure ℝ)

private def correctionShifted : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x + 64) (fun e => nomatch e)

private abbrev correctionArena : Arena where
  signature := signature
  Law R := ∀ (r : ℝ) (J : Set ℝ) (θ : ℝ), 0 < r → r ≤ 1 / 2 →
    ((∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) →
    ∃ (hK : MemLp (tailKernel 1 r J) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
          Real.sqrt (r * θ) - 1 -
          r * ((-Real.sin θ ^ 2 + R.readout () () ((θ ^ 2 - Real.sin θ ^ 2) / 3)) /
            (4 * θ))| ≤ 4 * r ^ 2

private theorem correctionShifted_fails : ¬ correctionArena.Law correctionShifted := by
  intro h
  let θ := Real.arctan (1 / 2)
  have hθ : 0 < θ := Real.arctan_pos.mpr (by norm_num)
  have hθ₁ : θ ≤ 1 / 2 := Real.arctan_le_self (by norm_num)
  obtain ⟨hK, hT, hactual⟩ := cauchy_corner_thin_correction (1 / 2) (Ioo 0 (1 / 2)) θ
    (by norm_num) le_rfl (Or.inl ⟨1 / 2, le_rfl, rfl, rfl⟩)
  obtain ⟨_, _, hshift⟩ := h (1 / 2) (Ioo 0 (1 / 2)) θ
    (by norm_num) le_rfl (Or.inl ⟨1 / 2, le_rfl, rfl, rfl⟩)
  let Z := traceNorm (integralKernelOp vol (tailKernel 1 (1 / 2) (Ioo 0 (1 / 2))) hK) hT /
    Real.sqrt (1 / 2 * θ) - 1
  let D := -Real.sin θ ^ 2 + Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)
  change |Z - 1 / 2 * (D / (4 * θ))| ≤ _ at hactual
  change |Z - 1 / 2 * ((-Real.sin θ ^ 2 +
    (Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3) + 64)) / (4 * θ))| ≤ _ at hshift
  rw [← add_assoc] at hshift
  change |Z - 1 / 2 * ((D + 64) / (4 * θ))| ≤ _ at hshift
  rw [abs_le] at hactual hshift
  have hbound : (1 / 2 : ℝ) * (64 / (4 * θ)) ≤ 2 := by
    norm_num at hactual hshift
    rw [add_div, mul_add] at hshift
    linarith only [hactual.2, hshift.1]
  have := (div_le_iff₀ (by positivity : 0 < 4 * θ)).1 (by linarith only [hbound] :
    (64 : ℝ) / (4 * θ) ≤ 4)
  linarith only [this, hθ₁]

def correctionFamily : Registration correctionArena (type_of% cauchy_corner_thin_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_correction, correctionShifted, correctionShifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    correctionArena.Law actual correctionShifted correctionShifted_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def correctionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_correction (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinCorrection.cauchy_corner_thin_correction.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection.correctionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨correctionArena⟩
  objectArena := .source ⟨correctionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source correctionArena ⟨correctionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "fn", "arg", "arg", "arg", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
