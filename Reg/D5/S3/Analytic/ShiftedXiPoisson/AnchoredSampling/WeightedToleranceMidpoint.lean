import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceNearSharp

/-! One dependent cost readout for the finite-scale midpoint estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
  (weighted_anchor_share_gain_midpoint)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (anchor discount_pos endpoint endpoint_sub outer)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedToleranceNearSharp (sample sample_mem)
open LeanInformationAudit Set

attribute [local irreducible] weightedCost

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => (ℝ × ℝ) → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w p z =>
    weightedCost (w.1 * p) (w.1 * (1 - p)) w.2.1 w.2.2 z.1 z.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def midpointArena : Arena where
  signature := signature
  Law R :=
    ∀ {q γ t p₁ p₂ : ℝ}, 0 < q → 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
      let cost := R.readout () ⟨q, γ, t⟩
      ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
        IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
        let η := (q / γ) ^ ((1 : ℝ) / 3)
        let u := (2 / outer t) ^ ((1 : ℝ) / 3)
        let J := (8 - 2 * t) * t / 4
        let G := (cost p₁ z₁ - cost p₂ z₂) / (q * (p₂ - p₁))
        let midpoint := (p₁ + p₂) / 2
        η ≤ 1 / 32 →
          |G - J / (u * η) - (8 - 2 * t) * outer t - 2 * t * anchor t -
            J * ((3 + (1 + midpoint) * t / 4) / 6)| ≤ 392 * η

private theorem zero_rejected : ¬ midpointArena.Law zeroReadout := by
  intro h
  let q := (1 / 32 : ℝ) ^ 3
  have hη : (q / 1) ^ ((1 : ℝ) / 3) = 1 / 32 := by
    dsimp [q]
    rw [div_one, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    norm_num
  have hmin (p : ℝ) : IsMinOn (zeroReadout.readout () ⟨q, 1, 1⟩ p) legalRatios sample := by
    intro _ _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := h (q := q) (γ := 1) (t := 1) (p₁ := 0) (p₂ := 1)
    (by dsimp [q]; positivity) zero_lt_one (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    sample_mem sample_mem (hmin 0) (hmin 1) hη.le
  change |(0 - 0) / (q * (1 - 0)) - (8 - 2 * 1) * 1 / 4 /
    ((2 / outer 1) ^ ((1 : ℝ) / 3) * (q / 1) ^ ((1 : ℝ) / 3)) -
    (8 - 2 * 1) * outer 1 - 2 * 1 * anchor 1 -
    (8 - 2 * 1) * 1 / 4 * ((3 + (1 + (0 + 1) / 2) * 1 / 4) / 6)| ≤
      392 * (q / 1) ^ ((1 : ℝ) / 3) at hbad
  rw [hη] at hbad
  norm_num [outer, anchor] at hbad
  let u := (4 : ℝ) ^ ((1 : ℝ) / 3)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu : u ≤ 2 := by
    have hbase : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
    have hb := Real.rpow_le_rpow (by norm_num) hbase (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at hb
  have hsing : 24 ≤ (3 / 2 : ℝ) / (u * (1 / 32)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hu]
  linarith only [hsing, (abs_le.mp hbad).1]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have h := endpoint_sub (γ := 1) (q := 1) ht (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) zero_le_one zero_le_one hx
  have hlt : endpoint 1 1 1 1 (1 / 4) < endpoint 1 1 1 0 (1 / 4) := by
    apply sub_pos.mp
    rw [h]
    simpa using discount_pos ht hx
  cases i
  exact ⟨⟨1, 1, 1⟩, 1, 0, fun he => hlt.ne (congrFun he sample)⟩

def midpointFamily :
    Registration midpointArena (type_of% @weighted_anchor_share_gain_midpoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_gain_midpoint, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity midpointArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def midpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_gain_midpoint) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint.weighted_anchor_share_gain_midpoint.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint.midpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨midpointArena⟩
  objectArena := .source ⟨midpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source midpointArena ⟨midpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint
