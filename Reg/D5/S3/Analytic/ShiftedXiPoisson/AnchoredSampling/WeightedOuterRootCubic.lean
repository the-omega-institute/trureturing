import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The cubic displacement depends on the original weighted scale-one cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
  (weighted_outer_root_cubic weighted_quadratic_threshold_slack)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (quadraticSignature quadraticActual quadraticZero quadratic_dependence)
open WeightedMovingScalePenalty (signature actual zeroReadout dependence)
open Filter LeanInformationAudit Set
open scoped Topology

private def outerRootArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ≤ α, opt δ ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, δ⟩) legalRatios (opt δ)) →
    let x := (opt 0).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let a := deriv (fun δ => (opt δ).1) 0
    let F := (2 / D) * ((2 * s + 1) * E + (3 * s + 1 / 2 - α * s * C) * C ^ 2 + a * C / (2 * s))
    0 < F ∧ Tendsto (fun δ => (√(1 - (opt δ).2) - C * δ - E * δ ^ 2) / δ ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 F)

private theorem zero_readout_rejected : ¬ outerRootArena.Law quadraticZero := by
  intro h
  let boundaryDesign : ℝ × ℝ := (1 / 2, 1)
  have hmem : boundaryDesign ∈ legalRatios := by norm_num [boundaryDesign, legalRatios]
  obtain ⟨hF, hlim⟩ := h (α := 1) (β := 1) (by norm_num) (by norm_num)
    (fun _ => boundaryDesign)
    (fun _ _ => ⟨hmem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  let x := boundaryDesign.1
  let D := 4 * scaleOneInnerCost 1 1 x + 1 * (2 - x)
  let C := (1 - x) / D
  have hx : x < 1 := hmem.2.1.trans_le hmem.2.2
  have hA := scaleOneInnerCost_pos (α := 1) (β := 1) zero_le_one zero_lt_one hmem.1 hx
  have hD : 0 < D := by dsimp only [D]; linarith
  have hC : 0 ≤ C := (div_pos (sub_pos.mpr hx) hD).le
  let E := 2 * (1 - x) * (2 * (1 - x) + 1) / D ^ 2
  have hs : 0 < 1 - x := sub_pos.mpr hx
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hnonpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (√(1 - boundaryDesign.2) - C * δ - E * δ ^ 2) / δ ^ 3 ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
    have hδpos : 0 < δ := hδ
    simp only [boundaryDesign, sub_self, Real.sqrt_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [mul_nonneg hC hδpos.le, mul_nonneg hE (sq_nonneg δ)])
      (pow_nonneg hδpos.le 3)
  exact hF.not_ge (le_of_tendsto hlim hnonpos)

def outerRootFamily : Registration outerRootArena (type_of% @weighted_outer_root_cubic) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_root_cubic, quadraticZero, zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    outerRootArena.Law quadraticActual quadraticZero zero_readout_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def outerRootAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_root_cubic) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic.weighted_outer_root_cubic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic.outerRootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outerRootArena⟩
  objectArena := .source ⟨outerRootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outerRootArena ⟨outerRootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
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

private def slackArena : Arena where
  signature := signature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ × ℝ → ℝ × ℝ,
    (∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, p⟩) legalRatios (opt p)) →
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let r := fun δ => C * δ + E * δ ^ 2
    let t := fun δ => 1 - (r δ) ^ 2
    let m := fun p : ℝ × ℝ => R.readout () ⟨α, β, p⟩ (opt p)
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), t δ ∈ Ioc 0 1 ∧ (opt (1, δ)).2 < t δ ∧
      t δ * (opt (t δ, δ)).2 = (opt (1, δ)).2 ∧
      m (t δ, δ) / (t δ) ^ 3 = m (1, δ)

private theorem slack_zero_readout_rejected : ¬ slackArena.Law zeroReadout := by
  intro h
  let boundaryDesign : ℝ × ℝ := (1 / 2, 1)
  have hmem : boundaryDesign ∈ legalRatios := by norm_num [boundaryDesign, legalRatios]
  have hh := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => boundaryDesign)
    (fun _ _ => ⟨hmem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have hfalse : ∀ᶠ _ in 𝓝[>] (0 : ℝ), False :=
    hh.mono fun _ hδ => not_lt_of_ge hδ.1.2 hδ.2.1
  exact hfalse.exists.choose_spec

def slackFamily : Registration slackArena (type_of% @weighted_quadratic_threshold_slack) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_quadratic_threshold_slack, zeroReadout, slack_zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    slackArena.Law actual zeroReadout slack_zero_readout_rejected
  dependence := dependence

set_option linter.style.longLine false in
def slackAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_quadratic_threshold_slack) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic.weighted_quadratic_threshold_slack.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic.slackFamily
  realizationSource := none
  generated := false
  arena := .source ⟨slackArena⟩
  objectArena := .source ⟨slackArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slackArena ⟨slackFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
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


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
