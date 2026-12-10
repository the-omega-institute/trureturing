import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

/-! A constant readout loses the weighted penalty at a clipped endpoint. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty (weighted_actual_cap_penalty)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedMovingScalePenalty (signature actual zeroReadout dependence)
open Filter LeanInformationAudit Set Asymptotics
open scoped Topology

private def capArena : Arena where
  signature := signature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ (opt : ℝ × ℝ → ℝ × ℝ),
    (∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧
      IsMinOn (R.readout () ⟨α, β, p⟩) legalRatios (opt p)) →
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let K := (4 - x) * D / s ^ 2
    let m := fun p : ℝ × ℝ => R.readout () ⟨α, β, p⟩ (opt p)
    let d := fun p : ℝ × ℝ => max (√(1 - p.1) - √(1 - (opt (1, p.2)).2)) 0
    let n := fun p : ℝ × ℝ => max (-p.2) 0
    (fun p => m p / p.1 ^ 3 - m (1, p.2) - K / 2 * d p ^ 2 - K * C * (n p * d p))
      =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)]
      (fun p => d p ^ 2 + n p * d p)

private theorem cap_zero_readout_rejected : ¬ capArena.Law zeroReadout := by
  intro h
  let z : ℝ × ℝ := (1 / 2, 1)
  have hz : z ∈ legalRatios := by
    change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  let x := z.1
  let D := 4 * scaleOneInnerCost 1 1 x + 1 * (2 - x)
  let C := (1 - x) / D
  let K := (4 - x) * D / (1 - x) ^ 2
  let path (t : ℝ) := (t, (0 : ℝ))
  have hx : 0 < x := hz.1
  have hx₁ : x < 1 := hz.2.1.trans_le hz.2.2
  have hD : 0 < D := by
    dsimp only [D]
    have hA := scaleOneInnerCost_pos (α := 1) (β := 1) zero_le_one zero_lt_one hx hx₁
    linarith
  have hK : 0 < K := by
    unfold K
    exact div_pos (mul_pos (by linarith) hD) (sq_pos_of_pos (sub_pos.mpr hx₁))
  have he := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => z)
    (fun _ _ => ⟨hz, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have ht : Tendsto path (𝓝[<] (1 : ℝ)) (𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic 1] (1, 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds, ?_⟩
    have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hpos] with t hlt hpos
    exact ⟨⟨hpos, (show t < 1 from hlt).le⟩, show (0 : ℝ) ≤ 1 from zero_le_one⟩
  let r : ℝ × ℝ → ℝ := fun p => √(1 - p.1)
  let n : ℝ × ℝ → ℝ := fun p => max (-p.2) 0
  change (fun p : ℝ × ℝ => 0 / p.1 ^ 3 - 0 -
    K / 2 * (max (r p - √(1 - z.2)) 0) ^ 2 -
    K * C * (n p * max (r p - √(1 - z.2)) 0))
    =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic 1] ((1, 0) : ℝ × ℝ)]
    (fun p => (max (r p - √(1 - z.2)) 0) ^ 2 + n p * max (r p - √(1 - z.2)) 0) at he
  have hslice : (fun t : ℝ => -(K / 2 * (√(1 - t)) ^ 2))
      =o[𝓝[<] (1 : ℝ)] (fun t => (√(1 - t)) ^ 2) := by
    simpa only [Function.comp_def, path, r, n, z, sub_self, Real.sqrt_zero, zero_div,
      sub_zero, neg_zero, max_eq_left (Real.sqrt_nonneg _), max_self, zero_mul, mul_zero,
      add_zero, zero_sub] using he.comp_tendsto ht
  have hm := hslice.bound (show 0 < K / 4 by positivity)
  obtain ⟨t, ht₁, ht₂⟩ := (hm.and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  have hsq : 0 < (√(1 - t)) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht₂))
  rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hsq.le] at ht₁
  have hle := le_of_mul_le_mul_right ht₁ hsq
  linarith

def capFamily : Registration capArena (type_of% @weighted_actual_cap_penalty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_actual_cap_penalty, zeroReadout, cap_zero_readout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    capArena.Law actual zeroReadout cap_zero_readout_rejected
  dependence := dependence


set_option linter.style.longLine false in
def capAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_actual_cap_penalty) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty.weighted_actual_cap_penalty.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty.capFamily
  realizationSource := none
  generated := false
  arena := .source ⟨capArena⟩
  objectArena := .source ⟨capArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capArena ⟨capFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty
