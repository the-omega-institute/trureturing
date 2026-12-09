import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The moving-scale penalty reads the original weighted inverse cost at each scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
  (weighted_moving_scale_penalty weighted_quartic_moving_cap)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
  (weightedCost weighted_outer_early_scale)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic (interiorDesign interiorDesign_mem)
open Asymptotics Filter LeanInformationAudit Set
open scoped Asymptotics Topology

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ × ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w z => weightedCost w.1 w.2.1 (w.1 - w.2.2.2) w.2.2.1 z.1 z.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def penaltyArena : Arena where
  signature := signature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ × ℝ → ℝ × ℝ,
    (∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, p⟩) legalRatios (opt p)) →
    let x := (opt (1, 0)).1
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := (1 - x) / D
    let K := (4 - x) * D / (1 - x) ^ 2
    let m := fun p : ℝ × ℝ => R.readout () ⟨α, β, p⟩ (opt p)
    let r := fun p : ℝ × ℝ => √(1 - p.1)
    (fun p => m p / p.1 ^ 3 - m (1, p.2) -
      K / 2 * ((max (r p - C * p.2) 0) ^ 2 - (max (-(C * p.2)) 0) ^ 2))
      =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)]
      (fun p => (r p + |p.2|) ^ 2)

private theorem zero_readout_rejected : ¬ penaltyArena.Law zeroReadout := by
  intro h
  have he := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  let x := interiorDesign.1
  let D := 4 * scaleOneInnerCost 1 1 x + 1 * (2 - x)
  let C := (1 - x) / D
  let K := (4 - x) * D / (1 - x) ^ 2
  let path (t : ℝ) := (t, (0 : ℝ))
  have hx : 0 < x := interiorDesign_mem.1
  have hx₁ : x < 1 := interiorDesign_mem.2.1.trans_le interiorDesign_mem.2.2
  have hD : 0 < D := by
    dsimp only [D]
    have hA := scaleOneInnerCost_pos (α := 1) (β := 1) zero_le_one zero_lt_one hx hx₁
    linarith
  have hK : 0 < K := by
    unfold K
    exact div_pos (mul_pos (by linarith) hD) (sq_pos_of_pos (sub_pos.mpr hx₁))
  have ht : Tendsto path (𝓝[<] (1 : ℝ)) (𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic 1] (1, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds, ?_⟩
    have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hpos] with t hlt hpos
    exact ⟨⟨hpos, (show t < 1 from hlt).le⟩, show (0 : ℝ) ≤ 1 from zero_le_one⟩
  have hslice : (fun t : ℝ => -(K / 2 * (√(1 - t)) ^ 2))
      =o[𝓝[<] (1 : ℝ)] (fun t => (√(1 - t)) ^ 2) := by
    change (fun p : ℝ × ℝ => 0 / p.1 ^ 3 - 0 -
      K / 2 * ((max (√(1 - p.1) - C * p.2) 0) ^ 2 - (max (-(C * p.2)) 0) ^ 2))
      =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic 1] ((1, 0) : ℝ × ℝ)]
      (fun p => (√(1 - p.1) + |p.2|) ^ 2) at he
    simpa only [Function.comp_def, path, zero_div, sub_zero, mul_zero, neg_zero,
      max_eq_left (Real.sqrt_nonneg _), max_self, zero_pow (by decide : 2 ≠ 0),
      abs_zero, add_zero, zero_sub] using he.comp_tendsto ht
  have hhalf : 0 < K / 4 := by positivity
  have hm := hslice.bound hhalf
  obtain ⟨t, ht₁, ht₂⟩ := (hm.and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  have hsq : 0 < (√(1 - t)) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht₂))
  rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hsq.le] at ht₁
  have hle := le_of_mul_le_mul_right ht₁ hsq
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have ht : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2 : ℝ) := by norm_num
  have h := (weighted_outer_early_scale (α := 1) (β := 1) (γ := 0)
    (by norm_num) (by norm_num) (by norm_num) ht).1
    (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨1, 1, (1 / 2, 1)⟩, ((1 / 3) / (2 / 3), 1), interiorDesign, ?_⟩
  change weightedCost 1 1 (1 - 1) (1 / 2) ((1 / 3) / (2 / 3)) 1 ≠
    weightedCost 1 1 (1 - 1) (1 / 2) (1 / 3) (2 / 3)
  rw [sub_self]
  exact h.ne

def penaltyFamily : Registration penaltyArena (type_of% @weighted_moving_scale_penalty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_moving_scale_penalty, zeroReadout, zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    penaltyArena.Law actual zeroReadout zero_readout_rejected
  dependence := dependence

set_option linter.style.longLine false in
def penaltyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_moving_scale_penalty) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty.weighted_moving_scale_penalty.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty.penaltyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨penaltyArena⟩
  objectArena := .source ⟨penaltyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source penaltyArena ⟨penaltyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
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
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty.weighted_quartic_moving_cap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty.quarticFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty
