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

end Reg.D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
