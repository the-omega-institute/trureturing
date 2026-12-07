import Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical
import D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff

/-! Source-bound arithmetic coefficient of the fixed-base inclusive Landau limit. -/

namespace Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff

open Complex Filter LeanInformationAudit Zeta23
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
open _root_.D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical (realMangoldt)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder
open _root_.D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness
open _root_.D5.S3.Weil.DirichletPolynomialMeanSquare
open _root_.Reg.Support
open Vertical.RightEdge (limitSignature limitActual limitRejected limit_dependence)

noncomputable section

abbrev arena : Arena where
  signature := limitSignature
  Law observation := ∀ {x : ℝ}, 1 < x →
    Tendsto (fun H : ℝ =>
      (∑ j ∈ positiveCutoff riemannHypothesis H,
        (zeroMult j.val : ℂ) * phase (ordinate j) (Real.log x)) / (H : ℂ)) atTop
      (𝓝 (-(observation.readout () () x : ℂ) /
        (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))))

private theorem rejected_law : ¬ arena.Law limitRejected := by
  intro h
  have h₀ := actual_fixed_phase_tendsto (x := 2) (by norm_num)
  have h₁ := h (x := 2) (by norm_num)
  have he := tendsto_nhds_unique h₀ h₁
  change -(realMangoldt 2 : ℂ) / (2 * (Real.pi : ℂ) * (Real.sqrt 2 : ℂ)) =
    -((realMangoldt 2 + 1 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (Real.sqrt 2 : ℂ)) at he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdiv : 2 * (Real.pi : ℂ) * (Real.sqrt 2 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hπ) hs
  have hneg := (div_left_inj' hdiv).mp he
  have hreal := Complex.ofReal_injective (neg_injective hneg)
  linarith

def evidence : Registration arena (type_of% @actual_fixed_phase_tendsto) where
  actual := limitActual
  bridge := Iff.rfl
  variation := ⟨actual_fixed_phase_tendsto, limitRejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law limitActual limitRejected rejected_law
  dependence := limit_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@actual_fixed_phase_tendsto) (Realization limitSignature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff.actual_fixed_phase_tendsto.audit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature (fun _ _ => realMangoldt) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
