import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent cost observations for equality in the share chord bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity
  (weighted_anchor_share_chord)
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
    ∀ η ∈ Ioc (0 : ℝ) 1, ∃ T ∈ Ioc (0 : ℝ) 1,
      (T < 1 ↔ η < anchorShareSaturationTolerance) ∧
      ∀ {γ t p₁ p₂ a : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
        p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ → a ∈ Ioo (0 : ℝ) 1 →
        let p := (1 - a) * p₁ + a * p₂
        let readCost := R.readout () ⟨η, γ, t⟩
        let cost := fun r z => readCost (r, z)
        ∀ {z₁ z₂ z : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios → z ∈ legalRatios →
          IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
          IsMinOn (cost p) legalRatios z →
          let chord := (1 - a) * cost p₁ z₁ + a * cost p₂ z₂
          chord ≤ cost p z ∧
            (chord = cost p z ↔ η ≤ anchorShareSaturationTolerance ∧ t = T)

private def sample : ℝ × ℝ := (1 / 4, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_share : (0 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem unit_share : (1 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨T, _, _, hT⟩ := h 1 unit_scale
  have hm (p : ℝ) :
      IsMinOn (fun z => zeroReadout.readout () ⟨1, 1, 1⟩ (p, z)) legalRatios sample := by
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hLaw := hT zero_lt_one unit_scale zero_share unit_share zero_lt_one hhalf
    sample_mem sample_mem sample_mem (hm 0) (hm 1) (hm ((1 - (1 / 2 : ℝ)) * 0 + (1 / 2) * 1))
  have ht : (1 : ℝ) ≤ anchorShareSaturationTolerance :=
    (hLaw.2.mp (by
      change (1 - (1 / 2 : ℝ)) * 0 + (1 / 2) * 0 = 0
      ring)).1
  exact (not_le_of_gt weighted_anchor_share_saturation.1.2) ht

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

def shareChordFamily : Registration arena (type_of% @weighted_anchor_share_chord) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_chord, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def shareChordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_chord) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity.weighted_anchor_share_chord.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity.shareChordFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨shareChordFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity
