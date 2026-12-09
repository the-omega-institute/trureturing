import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The full-tolerance comparison uses the original inverse cost on all legal allocations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
  (anchorShareSaturationTolerance weighted_anchor_share_saturation)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (endpoint discount endpoint_sub discount_pos)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

attribute [local irreducible] weightedCost

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w a =>
    weightedCost (w.2.1 * w.1 ^ 3 * a.1) (w.2.1 * w.1 ^ 3 * (1 - a.1))
      w.2.1 w.2.2 a.2.1 a.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    anchorShareSaturationTolerance ∈ Ioo (0 : ℝ) 1 ∧
    ∀ η ∈ Ioc (0 : ℝ) 1, ∃ T ∈ Ioc (0 : ℝ) 1,
      (T < 1 ↔ η < anchorShareSaturationTolerance) ∧
      ∀ {γ t : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
        let cost := R.readout () ⟨η, γ, t⟩
        (∀ p ∈ Icc (0 : ℝ) 1, ∃ z ∈ legalRatios,
          IsMinOn (fun z => cost (p, z)) legalRatios z) ∧
        ∀ {p₁ p₂ : ℝ}, p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
          ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios →
            IsMinOn (fun z => cost (p₁, z)) legalRatios z₁ →
            IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ →
            cost (p₂, z₂) < cost (p₁, z₁) ∧
              (z₂.1 < z₁.1 ↔ T < t) ∧
              (z₂.1 = z₁.1 ↔ η ≤ anchorShareSaturationTolerance ∧ t = T) ∧
              (z₁.1 < z₂.1 ↔ t < T ∨ anchorShareSaturationTolerance < η)

private def sample : ℝ × ℝ := (1 / 4, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_share : (0 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem unit_share : (1 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  rintro ⟨_, h⟩
  obtain ⟨T, _, _, hT⟩ := h 1 unit_scale
  have hm (p : ℝ) :
      IsMinOn (fun z => zeroReadout.readout () ⟨1, 1, 1⟩ (p, z)) legalRatios sample := by
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  exact (lt_irrefl (0 : ℝ)) ((hT zero_lt_one unit_scale).2 zero_share unit_share zero_lt_one
    sample_mem sample_mem (hm 0) (hm 1)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hx : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h := endpoint_sub (γ := 1) (q := 1) unit_scale zero_share unit_share
    zero_le_one zero_le_one hx
  have hlt : endpoint 1 1 1 1 (1 / 4) < endpoint 1 1 1 0 (1 / 4) := by
    apply sub_pos.mp
    rw [h]
    simpa using discount_pos unit_scale hx
  cases i
  refine ⟨⟨1, 1, 1⟩, (1, sample), (0, sample), ?_⟩
  change weightedCost (1 * 1 ^ 3 * 1) (1 * 1 ^ 3 * (1 - 1)) 1 1 (1 / 4) 1 ≠
    weightedCost (1 * 1 ^ 3 * 0) (1 * 1 ^ 3 * (1 - 0)) 1 1 (1 / 4) 1
  simpa only [endpoint, one_pow, mul_one, one_mul] using hlt.ne

def saturationFamily : Registration arena (type_of% @weighted_anchor_share_saturation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_saturation, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def saturationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_saturation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation.weighted_anchor_share_saturation.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation.saturationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨saturationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["arg", "body", "body", "arg", "body", "arg", "arg", "body", "body",
        "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
