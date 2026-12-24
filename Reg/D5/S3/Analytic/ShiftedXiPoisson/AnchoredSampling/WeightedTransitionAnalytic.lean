import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The analytic optimizer branch reads the original weighted scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
  (weighted_optimizer_root_analytic)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (interiorDesign interiorDesign_mem quadraticSignature quadraticActual quadraticZero
    quadratic_dependence)
open Filter LeanInformationAudit Set
open scoped Topology

private def analyticArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    ∃ branch : ℝ → ℝ × ℝ, AnalyticAt ℝ branch 0 ∧ branch 0 = ((opt 0).1, 0) ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] fun δ => ((opt δ).1, Real.sqrt (1 - (opt δ).2))

private theorem analytic_zero_rejected : ¬ analyticArena.Law quadraticZero := by
  intro h
  obtain ⟨branch, hanalytic, hzero, hevent⟩ :=
    h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
      (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
        change (0 : ℝ) ≤ 0
        exact le_rfl⟩)
  have hlim : Tendsto (fun δ => (branch δ).2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (continuous_snd.continuousAt.comp hanalytic.continuousAt).tendsto
    change Tendsto (fun δ => (branch δ).2) (𝓝 0) (𝓝 (branch 0).2) at ht
    rw [hzero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hroot : Tendsto (fun _ : ℝ => Real.sqrt (1 - interiorDesign.2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hlim.congr'
    exact hevent.mono fun _ hδ => congrArg Prod.snd hδ
  have hs := tendsto_nhds_unique tendsto_const_nhds hroot
  have hp : 0 < Real.sqrt (1 - interiorDesign.2) :=
    Real.sqrt_pos.2 (by norm_num [interiorDesign])
  exact hp.ne' hs

def analyticFamily : Registration analyticArena (type_of% @weighted_optimizer_root_analytic) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_optimizer_root_analytic, quadraticZero, analytic_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    analyticArena.Law quadraticActual quadraticZero analytic_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def analyticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_optimizer_root_analytic) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic.weighted_optimizer_root_analytic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic.analyticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨analyticArena⟩
  objectArena := .source ⟨analyticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source analyticArena ⟨analyticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAnalytic
