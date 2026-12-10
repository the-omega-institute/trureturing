import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

/-! A constant cost readout loses the fourth-order clipping penalty. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty (weighted_quartic_moving_cap)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic (scaleOneInnerCost scaleOneInnerCost_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic (interiorDesign interiorDesign_mem)
open WeightedMovingScalePenalty (signature actual zeroReadout dependence)
open Filter LeanInformationAudit Set
open scoped Topology

private def quarticArena : Arena where
  signature := signature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ (offset : ℝ) (opt : ℝ × ℝ → ℝ × ℝ),
    (∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, p⟩) legalRatios (opt p)) →
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let K := (4 - x) * D / s ^ 2
    let r := fun δ => C * δ + offset * δ ^ 2
    let t := fun δ => 1 - (r δ) ^ 2
    let m := fun p : ℝ × ℝ => R.readout () ⟨α, β, p⟩ (opt p)
    Tendsto (fun δ => (m (t δ, δ) / (t δ) ^ 3 - m (1, δ)) / δ ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * (max (offset - E) 0) ^ 2))

private theorem quartic_zero_readout_rejected : ¬ quarticArena.Law zeroReadout := by
  intro h
  let x := interiorDesign.1
  let s := 1 - x
  let D := 4 * scaleOneInnerCost 1 1 x + 1 * (2 - x)
  let E := 2 * s * (2 * s + 1) / D ^ 2
  let K := (4 - x) * D / s ^ 2
  have hx : 0 < x := interiorDesign_mem.1
  have hx₁ : x < 1 := interiorDesign_mem.2.1.trans_le interiorDesign_mem.2.2
  have hD : 0 < D := by
    dsimp only [D]
    have hA := scaleOneInnerCost_pos (α := 1) (β := 1) zero_le_one zero_lt_one hx hx₁
    linarith
  have hK : 0 < K :=
    div_pos (mul_pos (by linarith) hD) (sq_pos_of_pos (sub_pos.mpr hx₁))
  have hbad := h (α := 1) (β := 1) (by norm_num) (by norm_num) (E + 1)
    (fun _ => interiorDesign) (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  let t (δ : ℝ) := 1 - (s / D * δ + (E + 1) * δ ^ 2) ^ 2
  change Tendsto (fun δ : ℝ => ((0 : ℝ) / (t δ) ^ 3 - 0) / δ ^ 4)
    (𝓝[>] (0 : ℝ)) (𝓝 (K / 2 * (max (E + 1 - E) 0) ^ 2)) at hbad
  have hlim : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (K / 2)) := by
    simpa only [zero_div, sub_zero, add_sub_cancel_left, max_eq_left zero_le_one, one_pow, mul_one]
      using hbad
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℝ)))
  linarith

def quarticFamily : Registration quarticArena (type_of% @weighted_quartic_moving_cap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_quartic_moving_cap, zeroReadout, quartic_zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    quarticArena.Law actual zeroReadout quartic_zero_readout_rejected
  dependence := dependence

set_option linter.style.longLine false in
def quarticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_quartic_moving_cap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty.weighted_quartic_moving_cap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty.quarticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticArena⟩
  objectArena := .source ⟨quarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticArena ⟨quarticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty
