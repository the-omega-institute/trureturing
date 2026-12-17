import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The sharp gain compares actual weighted inverse costs at a fixed total tolerance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
  (weighted_anchor_share_gain_sharp)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (endpoint endpoint_sub discount_pos)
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
    weightedCost (w.1 * a.1) (w.1 * (1 - a.1)) w.2.1 w.2.2 a.2.1 a.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {q γ t : ℝ}, 0 < q → 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
      let cost := R.readout () ⟨q, γ, t⟩
      (∀ p ∈ Icc (0 : ℝ) 1, ∃ z ∈ legalRatios,
        IsMinOn (fun z => cost (p, z)) legalRatios z) ∧
      (∀ {p₁ p₂ : ℝ}, p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ →
        ∀ {z₁ z₂ : ℝ × ℝ}, z₁ ∈ legalRatios →
          IsMinOn (fun z => cost (p₂, z)) legalRatios z₂ →
          8 * q * (p₂ - p₁) < cost (p₁, z₁) - cost (p₂, z₂)) ∧
      ∀ η ∈ Ioc (0 : ℝ) (1 / 32), q = η ^ 3 → γ = 1 → t = η ^ 2 →
        ∃ z₁ ∈ legalRatios, ∃ z₂ ∈ legalRatios,
          IsMinOn (fun z => cost (0, z)) legalRatios z₁ ∧
          IsMinOn (fun z => cost (1, z)) legalRatios z₂ ∧
          let gain := (cost (0, z₁) - cost (1, z₂)) / q
          8 < gain ∧ gain ≤ 8 + 54 * η

private def sample : ℝ × ℝ := (1 / 4, 1)

private theorem sample_mem : sample ∈ legalRatios := by
  norm_num [sample, legalRatios]

private theorem unit_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
private theorem zero_share : (0 : ℝ) ∈ Icc 0 1 := by norm_num
private theorem unit_share : (1 : ℝ) ∈ Icc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hm : IsMinOn (fun z => zeroReadout.readout () ⟨1, 1, 1⟩ (1, z)) legalRatios sample := by
    intro _ _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hbad := (h zero_lt_one zero_lt_one unit_scale).2.1 zero_share unit_share zero_lt_one
    sample_mem hm
  change (8 : ℝ) * 1 * (1 - 0) < 0 - 0 at hbad
  norm_num at hbad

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
  exact ⟨⟨1, 1, 1⟩, (1, sample), (0, sample), hlt.ne⟩

def sharpGainFamily : Registration arena (type_of% @weighted_anchor_share_gain_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_gain_sharp, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def sharpGainAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_gain_sharp) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain.weighted_anchor_share_gain_sharp.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain.sharpGainFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sharpGainFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSharpGain
