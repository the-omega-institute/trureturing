import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceMidpoint

/-! One dependent cost readout for the first share-width correction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth
  (weighted_anchor_share_gain_width)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (anchor outer)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedToleranceMidpoint (signature actual zeroReadout dependence)
open WeightedToleranceNearSharp (sample sample_mem)
open LeanInformationAudit Set

private def widthArena : Arena where
  signature := signature
  Law R :=
    ∀ {q γ t p₁ p₂ : ℝ}, 0 < q → 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
      p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
      let cost := R.readout () ⟨q, γ, t⟩
      ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
        IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
        let η := (q / γ) ^ ((1 : ℝ) / 3)
        let s := (2 / outer t) ^ ((1 : ℝ) / 3) * η
        let J := (8 - 2 * t) * t / 4
        let K := (8 - 2 * t) * outer t
        let G := (cost p₁ z₁ - cost p₂ z₂) / (q * (p₂ - p₁))
        let midpoint := (p₁ + p₂) / 2
        let R := G - J / s - K - 2 * t * anchor t - J * ((3 + (1 + midpoint) * t / 4) / 6)
        η ≤ 1 / 32 →
          |R - s * (K + J * (((3 - (1 + midpoint) * t / 4) / 6) ^ 2 +
            t ^ 2 * (p₂ - p₁) ^ 2 / 6912))| ≤ 552 * η ^ 2

private theorem zero_rejected : ¬ widthArena.Law zeroReadout := by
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
  let η := (q / 1) ^ ((1 : ℝ) / 3)
  let u := (4 : ℝ) ^ ((1 : ℝ) / 3)
  let s := (2 / outer (1 : ℝ)) ^ ((1 : ℝ) / 3) * η
  let J := (8 - 2 * (1 : ℝ)) * 1 / 4
  let K := (8 - 2 * (1 : ℝ)) * outer 1
  let m := (0 + 1 : ℝ) / 2
  change |(0 - 0) / (q * (1 - 0)) - J / s - K - 2 * 1 * anchor 1 -
      J * ((3 + (1 + m) * 1 / 4) / 6) -
      s * (K + J * (((3 - (1 + m) * 1 / 4) / 6) ^ 2 + 1 ^ 2 * (1 - 0) ^ 2 / 6912))| ≤
    552 * η ^ 2 at hbad
  have hη' : η = 1 / 32 := hη
  have hs : s = u * (1 / 32) := by
    dsimp only [s, u]
    rw [hη']
    norm_num [outer]
  rw [hs, hη'] at hbad
  norm_num [J, K, m, outer, anchor] at hbad
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu : u ≤ 2 := by
    have hbase : (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
    have hb := Real.rpow_le_rpow (by norm_num) hbase (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at hb
  have hsing : 24 ≤ (3 / 2 : ℝ) / (u * (1 / 32)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hu]
  linarith only [hsing, (abs_le.mp hbad).1, hu0]

def widthFamily :
    Registration widthArena (type_of% @weighted_anchor_share_gain_width) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_gain_width, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity widthArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def widthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_gain_width) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth.weighted_anchor_share_gain_width.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth.widthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨widthArena⟩
  objectArena := .source ⟨widthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source widthArena ⟨widthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceWidth
