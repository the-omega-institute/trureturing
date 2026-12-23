import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent observations of the original cost in the fixed-scale curvature limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
open WeightedToleranceSaturationCurvatureRate
  (weighted_anchor_share_saturation_curvature_rate)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (allocationCost critical criticalParameter discount_pos endpoint endpoint_sub threshold)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
  (critical_mem depth physical_depth transformedSlice)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
  (depthDiscount)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Set
open scoped Topology

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
namespace WeightedToleranceSaturationCurvatureRate

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × (ℝ × ℝ))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w a => allocationCost w.1 a.1 w.2 a.2.1 a.2.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R :=
    ∀ {γ t : ℝ}, 0 < γ → t ∈ Ioc 0 1 →
    let readCost := R.readout () ⟨γ, t⟩
    let cost := fun η r z => readCost (η, r, z)
    ∀ (opt : ℝ → ℝ → ℝ × ℝ),
      (∀ η ∈ Ioc 0 1, ∀ r ∈ Ioo 0 1,
        opt η r ∈ legalRatios ∧ IsMinOn (cost η r) legalRatios (opt η r)) →
      ∀ p ∈ Ioo 0 1,
        let v := criticalParameter t
        let x := critical t
        let K := threshold v
        let η₀ := K⁻¹ ^ ((1 : ℝ) / 3)
        let q := fun η : ℝ => γ * η ^ 3
        let δ := fun η : ℝ => 1 - η ^ 3 * K
        let a := fun η => depth t (opt η p).1
        let a₀ := depth t x
        let F := fun η => transformedSlice γ (q η) t p
        let D := depthDiscount t
        let H₀ := deriv (deriv (F η₀)) a₀
        let C := (2 * (1 - a₀) / t) * ((8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2)
        let m := fun η r => cost η r (opt η r)
        let L := 𝓝[Ioc 0 1 \ {η₀}] η₀
        let coefficient := (q η₀) ^ 2 * (C * deriv (deriv D) a₀) ^ 2 / H₀ ^ 3
        η₀ ∈ Ioo 0 1 ∧ δ η₀ = 0 ∧ a₀ ∈ Ioo 0 (depth t 1) ∧ a η₀ = a₀ ∧
          0 < H₀ ∧ 0 < coefficient ∧
          Tendsto (fun η => (a η - a₀) / δ η) L (𝓝 (-C / H₀)) ∧
          Tendsto (fun η => -deriv (deriv (m η)) p / (δ η) ^ 2) L (𝓝 coefficient)

private theorem unit : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private def sample : ℝ × ℝ := ((1 + critical 1) / 2, 1)

private theorem sample_legal : sample.1 ∈ Ioo 0 1 := by
  have hc := critical_mem unit
  exact ⟨by dsimp [sample]; linarith only [hc.1], by dsimp [sample]; linarith only [hc.2]⟩

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hmin : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1,
      sample ∈ legalRatios ∧
        IsMinOn (fun z => zeroReadout.readout () ⟨1, 1⟩ (η, r, z)) legalRatios sample :=
    fun _ _ _ _ => ⟨⟨sample_legal.1, sample_legal.2, le_rfl⟩, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩
  have hp : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have he := (h zero_lt_one unit (fun _ _ => sample) hmin (1 / 2) hp).2.2.2.1
  change depth 1 sample.1 = depth 1 (critical 1) at he
  have hphys (x : ℝ) (hx : x ≤ 1) :
      _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.physicalDepth
        (depth 1 x) = x := by
    simpa only [one_mul] using physical_depth (t := 1) (x := x) (by simpa only [one_mul] using hx)
  have hs := (hphys sample.1 sample_legal.2.le).symm.trans
    ((congrArg _ he).trans (hphys (critical 1) (critical_mem unit).2.le))
  change (1 + critical 1) / 2 = critical 1 at hs
  linarith only [hs, (critical_mem unit).2]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hs := endpoint_sub (γ := 1) (q := 1) (p₁ := 0) (p₂ := 1) unit
    (by norm_num) (by norm_num) zero_le_one zero_le_one sample_legal
  have hlt : endpoint 1 1 1 1 sample.1 < endpoint 1 1 1 0 sample.1 := by
    apply sub_pos.mp
    rw [hs]
    simpa using discount_pos unit sample_legal
  cases i
  refine ⟨⟨1, 1⟩, (1, 1, sample), (1, 0, sample), ?_⟩
  change allocationCost 1 1 1 1 sample ≠ allocationCost 1 1 1 0 sample
  simpa only [allocationCost, endpoint, sample, one_pow, mul_one, one_mul] using hlt.ne

def saturationCurvatureRateFamily :
    Registration arena (type_of% @weighted_anchor_share_saturation_curvature_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_anchor_share_saturation_curvature_rate, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def saturationCurvatureRateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_anchor_share_saturation_curvature_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate.weighted_anchor_share_saturation_curvature_rate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate.saturationCurvatureRateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨saturationCurvatureRateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeightedToleranceSaturationCurvatureRate
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling
