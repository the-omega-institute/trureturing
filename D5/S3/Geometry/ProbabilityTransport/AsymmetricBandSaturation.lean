/- GID: D5/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Asymmetric saturation on one reference component with compensation on another. -/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.LinearCombination

/-!
# Asymmetric saturation of a reference component

Two laws use the two endpoints of a relative weight interval on the same
component. A second component pays for the change of mass in each law.
The common measure and the two residual transfers are given explicitly.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace CostTransport

/-- A reference decomposition into a remainder and two bands supports a
simultaneous transfer in opposite directions. The common part and two residual
measures give laws between weights $1-a$ and $1+b$ of the reference. -/
theorem asymmetric_band_saturation {X : Type*} [MeasurableSpace X]
    (P remainder low high : Measure X) [IsProbabilityMeasure P]
    [IsFiniteMeasure remainder] [IsFiniteMeasure low] [IsFiniteMeasure high]
    (hsplit : remainder + low + high = P)
    (a b k : ℝ≥0) (ha : a ≤ 1)
    (hdown : k * b ≤ a) (hup : k * a ≤ b)
    (hbalance : (k : ℝ) * low.real univ = high.real univ) :
    ∃ common : Measure X, IsFiniteMeasure common ∧
      common = remainder + (1 - k * b) • low + (1 - a) • high ∧
      let down := common + (k * (a + b)) • low
      let up := common + (a + b) • high
      IsProbabilityMeasure down ∧ IsProbabilityMeasure up ∧
      (1 - a) • P ≤ down ∧ down ≤ (1 + b) • P ∧
      (1 - a) • P ≤ up ∧ up ≤ (1 + b) • P := by
  have hk : k * b ≤ 1 := hdown.trans ha
  have hdownCoef : 1 - k * b + k * (a + b) = 1 + k * a := by
    apply NNReal.eq
    push_cast [NNReal.coe_sub hk]
    ring
  have hupCoef : 1 - a + (a + b) = 1 + b := by
    apply NNReal.eq
    push_cast [NNReal.coe_sub ha]
    ring
  let common := remainder + (1 - k * b) • low + (1 - a) • high
  have down_eq : common + (k * (a + b)) • low =
      remainder + (1 + k * a) • low + (1 - a) • high := by
    dsimp only [common]
    rw [add_right_comm (remainder + _) _ _, add_assoc remainder,
      ← add_smul, hdownCoef]
  have up_eq : common + (a + b) • high =
      remainder + (1 - k * b) • low + (1 + b) • high := by
    dsimp only [common]
    rw [add_assoc (remainder + _), ← add_smul, hupCoef]
  have href : remainder.real univ + low.real univ + high.real univ = 1 := by
    have h := congrArg (fun μ : Measure X => μ.real univ) hsplit
    change (remainder + low + high).real univ = P.real univ at h
    rw [measureReal_add_apply (by finiteness) (by finiteness),
      measureReal_add_apply (by finiteness) (by finiteness), probReal_univ (μ := P)] at h
    exact h
  have prob_down : IsProbabilityMeasure
      (remainder + (1 + k * a) • low + (1 - a) • high) := by
    apply isProbabilityMeasure_iff_real.2
    rw [measureReal_add_apply (by finiteness) (by finiteness),
      measureReal_add_apply (by finiteness) (by finiteness)]
    simp only [measureReal_nnreal_smul_apply, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_one, NNReal.coe_sub ha]
    calc
      remainder.real univ + (1 + (k : ℝ) * a) * low.real univ +
          (1 - (a : ℝ)) * high.real univ =
        remainder.real univ + low.real univ + high.real univ := by
          linear_combination (a : ℝ) * hbalance
      _ = 1 := href
  have prob_up : IsProbabilityMeasure
      (remainder + (1 - k * b) • low + (1 + b) • high) := by
    apply isProbabilityMeasure_iff_real.2
    rw [measureReal_add_apply (by finiteness) (by finiteness),
      measureReal_add_apply (by finiteness) (by finiteness)]
    simp only [measureReal_nnreal_smul_apply, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_one, NNReal.coe_sub hk]
    calc
      remainder.real univ + (1 - (k : ℝ) * b) * low.real univ +
          (1 + (b : ℝ)) * high.real univ =
        remainder.real univ + low.real univ + high.real univ := by
          linear_combination -(b : ℝ) * hbalance
      _ = 1 := href
  have hbase : 1 - a ≤ (1 : ℝ≥0) := tsub_le_self
  have htop : (1 : ℝ≥0) ≤ 1 + b := le_add_of_nonneg_right b.coe_nonneg
  have hlow_min : 1 - a ≤ 1 - k * b := tsub_le_tsub_left hdown 1
  have hlow_max : 1 + k * a ≤ 1 + b := add_le_add_right hup 1
  have hlow₁ : (1 : ℝ≥0) ≤ 1 + k * a := le_add_of_nonneg_right (k * a).coe_nonneg
  have hlow₂ : 1 - k * b ≤ (1 : ℝ≥0) := tsub_le_self
  have scale_mono (μ : Measure X) {x y : ℝ≥0} (h : x ≤ y) : x • μ ≤ y • μ := by
    intro s
    simp only [Measure.coe_nnreal_smul_apply]
    gcongr
  have hrem_min : (1 - a) • remainder ≤ remainder := by
    simpa using scale_mono remainder hbase
  have hrem_max : remainder ≤ (1 + b) • remainder := by
    simpa using scale_mono remainder htop
  refine ⟨common, by dsimp [common]; infer_instance, rfl, ?_⟩
  dsimp only
  rw [down_eq, up_eq]
  refine ⟨prob_down, prob_up, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit, smul_add, smul_add]
    exact add_le_add (add_le_add hrem_min (scale_mono low (hbase.trans hlow₁))) le_rfl
  · rw [← hsplit, smul_add, smul_add]
    exact add_le_add (add_le_add hrem_max (scale_mono low hlow_max))
      (scale_mono high (hbase.trans htop))
  · rw [← hsplit, smul_add, smul_add]
    exact add_le_add (add_le_add hrem_min (scale_mono low hlow_min))
      (scale_mono high (hbase.trans htop))
  · rw [← hsplit, smul_add, smul_add]
    exact add_le_add (add_le_add hrem_max (scale_mono low (hlow₂.trans htop))) le_rfl

end CostTransport
