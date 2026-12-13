import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual
import Reg.Support.SingleDependentReadout

/-! The finite-part observation in the residual inequality. -/

set_option autoImplicit false

noncomputable section

open _root_.D5.S3.Analytic.Fourier.CauchyCornerFinitePart
open _root_.D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => finitePart r) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ r => finitePart r + 3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law V := ∃ d ∈ Icc (Real.log 2 / 2) (Real.sqrt 2), Tendsto finitePart atTop (𝓝 d) ∧
    (∀ r : ℝ, 0 ≤ r → 0 < residualLowerBound r ∧
      residualLowerBound r ≤ d - V.readout () () r) ∧
    Tendsto (fun r : ℝ => r * residualLowerBound r) atTop (𝓝 (1 / 4))

private theorem shifted_fails : ¬ arena.Law shifted := by
  rintro ⟨d, hd, _, hbound, _⟩
  obtain ⟨hpos, hle⟩ := hbound 0 le_rfl
  change residualLowerBound 0 ≤ d - (finitePart 0 + 3) at hle
  rw [cauchy_corner_finite_part.1, zero_add] at hle
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [hpos, hle, hd.2, hs]

def evidence : Registration arena (type_of% cauchy_corner_finite_part_residual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_finite_part_residual, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := by
    change ObservationalDependence signature actual
    intro _
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    change finitePart 0 ≠ finitePart 1
    exact ((cauchy_corner_finite_part.2.1 0 1 le_rfl zero_le_one).2 zero_lt_one).ne

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_finite_part_residual (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual.cauchy_corner_finite_part_residual.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => finitePart r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "fn", "arg", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual
