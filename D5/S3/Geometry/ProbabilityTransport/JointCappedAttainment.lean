/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedAttainment
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedAttainment
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A finite cap measure gives an attained relaxed readout bound on compact support. -/

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace CostTransport.JointCappedAttainment

private theorem supported_readout_extension {K : Set ℝ} (hK : IsCompact K)
    (f : ℝ → ℝ) (hf : ContinuousOn f K) :
    ∃ g : ℝ →ᵇ ℝ, EqOn f g K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : C(K, ℝ) := ⟨f ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g', -, heq⟩ :=
    BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
      (ContinuousMap.equivBoundedOfCompact K ℝ g) hK.isClosed.isClosedEmbedding_subtypeVal
  exact ⟨g', fun t ht => (congrFun heq ⟨t, ht⟩).symm⟩

/-- Compact support and a finite cap give a maximizing measure pair. -/
theorem exists_maximizing_capped_pair {K : Set ℝ} (hK : IsCompact K) (readout : ℝ → ℝ)
    (hReadout : ContinuousOn readout K) (cap : FiniteMeasure ℝ)
    (hCapSupport : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K) (rho : ℝ) (hRho : 0 ≤ rho) :
    ∃ p n : FiniteMeasure ℝ, (∀ᵐ t ∂(p : Measure ℝ), t ∈ K) ∧
      (n : Measure ℝ) ≤ (cap : Measure ℝ) ∧ p.mass = n.mass ∧ (p.mass : ℝ) ≤ rho / 2 ∧
      (∫ t : ℝ, t ∂(p : Measure ℝ)) = ∫ t : ℝ, t ∂(n : Measure ℝ) ∧
      ∀ p' n' : FiniteMeasure ℝ, (∀ᵐ t ∂(p' : Measure ℝ), t ∈ K) →
        (n' : Measure ℝ) ≤ (cap : Measure ℝ) → p'.mass = n'.mass → (p'.mass : ℝ) ≤ rho / 2 →
        (∫ t : ℝ, t ∂(p' : Measure ℝ)) = (∫ t : ℝ, t ∂(n' : Measure ℝ)) →
        (∫ t, readout t ∂(p' : Measure ℝ)) - (∫ t, readout t ∂(n' : Measure ℝ)) ≤
          (∫ t, readout t ∂(p : Measure ℝ)) - ∫ t, readout t ∂(n : Measure ℝ) := by
  let budget : ℝ≥0 := ⟨rho / 2, div_nonneg hRho (by norm_num)⟩
  obtain ⟨time, hTime⟩ := supported_readout_extension hK (fun t : ℝ => t) continuousOn_id
  obtain ⟨value, hValue⟩ := supported_readout_extension hK readout hReadout
  let M := FiniteMeasure ℝ
  let supported (m : M) := m Kᶜ = 0
  have support_iff (m : M) : supported m ↔ ∀ᵐ t ∂(m : Measure ℝ), t ∈ K :=
    FiniteMeasure.null_iff_toMeasure_null m Kᶜ
  have subset_cap_support (m : M) (hm : (m : Measure ℝ) ≤ (cap : Measure ℝ)) :
      supported m :=
    (support_iff m).mpr (ae_mono hm hCapSupport)
  have integral_eq (g : ℝ →ᵇ ℝ) (f : ℝ → ℝ) (hf : EqOn f g K) (m : M)
      (hm : supported m) : (∫ t, f t ∂(m : Measure ℝ)) = ∫ t, g t ∂(m : Measure ℝ) :=
    integral_congr_ae (((support_iff m).mp hm).mono hf)
  let moment (f : ℝ →ᵇ ℝ) (m : M) := ∫ t, f t ∂(m : Measure ℝ)
  let bounded (b : ℝ≥0) := {m : M | m.mass ≤ b ∧ supported m}
  let allocation := (bounded budget) ×ˢ ((bounded budget) ×ˢ bounded cap.mass)
  let constraints := {z : M × M × M | z.1.mass = z.2.1.mass ∧
    moment time z.1 = moment time z.2.1 ∧ z.2.1 + z.2.2 = cap}
  let loss (z : M × M × M) := moment value z.1 - moment value z.2.1
  have hBounds (b : ℝ≥0) : IsCompact (bounded b) :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact b hK
  have hAllocation : IsCompact allocation :=
    (hBounds budget).prod ((hBounds budget).prod (hBounds cap.mass))
  have hMoment (f : ℝ →ᵇ ℝ) : Continuous (moment f) :=
    FiniteMeasure.continuous_integral_boundedContinuousFunction f
  have hConstraints : IsClosed constraints :=
    (isClosed_eq (FiniteMeasure.continuous_mass.comp continuous_fst)
      (FiniteMeasure.continuous_mass.comp continuous_snd.fst)).inter
      ((isClosed_eq ((hMoment time).comp continuous_fst)
        ((hMoment time).comp continuous_snd.fst)).inter
          (isClosed_eq (continuous_snd.fst.add continuous_snd.snd) continuous_const))
  have hNonempty : (allocation ∩ constraints).Nonempty := by
    have hCap : supported cap := (support_iff cap).mpr hCapSupport
    refine ⟨(0, 0, cap), ?_⟩
    simp [allocation, bounded, supported, constraints, hCap]
    rfl
  have hLoss : Continuous loss :=
    ((hMoment value).comp continuous_fst).sub ((hMoment value).comp continuous_snd.fst)
  obtain ⟨⟨p, n, slack⟩, ⟨⟨⟨hMass, hp⟩, ⟨_, hn⟩, _⟩,
    ⟨hEqual, hMean, hCap⟩⟩, hMax⟩ :=
    (hAllocation.inter_right hConstraints).exists_isMaxOn hNonempty hLoss.continuousOn
  have hAdd : (n : Measure ℝ) + (slack : Measure ℝ) = cap :=
    congrArg FiniteMeasure.toMeasure hCap
  have hBound : (p.mass : ℝ) ≤ rho / 2 := hMass
  have hDom : (n : Measure ℝ) ≤ (cap : Measure ℝ) :=
    hAdd ▸ Measure.le_add_right le_rfl
  refine ⟨p, n, (support_iff p).mp hp, hDom, hEqual, hBound, ?_, ?_⟩
  · rw [integral_eq time (fun t => t) hTime p hp, integral_eq time (fun t => t) hTime n hn]
    exact hMean
  intro p' n' hp' hDom' hEqual' hMass' hMean'
  have hpS := (support_iff p').mpr hp'
  have hnS := subset_cap_support n' hDom'
  have hSubLe : (cap : Measure ℝ) - (n' : Measure ℝ) ≤ cap := Measure.sub_le
  let : IsFiniteMeasure ((cap : Measure ℝ) - (n' : Measure ℝ)) :=
    isFiniteMeasure_of_le cap hSubLe
  let slack' : M := ⟨(cap : Measure ℝ) - (n' : Measure ℝ), inferInstance⟩
  have hSlackMass : slack'.mass ≤ cap.mass := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    exact hSubLe univ
  have hSlackEq : n' + slack' = cap := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add, add_comm]
    exact Measure.sub_add_cancel_of_le hDom'
  have hMean'' : moment time p' = moment time n' := by
    rw [integral_eq time (fun t => t) hTime p' hpS, integral_eq time (fun t => t) hTime n' hnS] at hMean'
    exact hMean'
  have hBound' : p'.mass ≤ budget := hMass'
  have hFeasible : (p', n', slack') ∈ allocation ∩ constraints :=
    ⟨⟨⟨hBound', hpS⟩, ⟨hEqual' ▸ hBound', hnS⟩,
       hSlackMass, subset_cap_support slack' hSubLe⟩, ⟨hEqual', hMean'', hSlackEq⟩⟩
  rw [integral_eq value readout hValue p' hpS, integral_eq value readout hValue n' hnS,
    integral_eq value readout hValue p hp, integral_eq value readout hValue n hn]
  exact hMax hFeasible

end CostTransport.JointCappedAttainment
