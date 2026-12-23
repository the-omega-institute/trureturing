/- GID: D5/S3/ConceptDynamics/Experiment/CalibratedBinaryDrift
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/CalibratedBinaryDrift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact total variation tolerance for the fixed-low calibrated binary channel. -/

import D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
import D5.S3.TotalVariation.Pinsker

/-! Sharp detector-law tolerance with a fixed low-preparation law. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift

open D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
open D5.S3.TotalVariation.Pinsker

/-- The lower bin bound from the most separated admissible click rates. -/
noncomputable def lowerMass (lo hi mass : ℝ) : ℝ :=
  ((1 - hi) * mass) / (1 - lo)

/-- A probability mass upper bound of one expresses the vacuous endpoint when lo is zero. -/
noncomputable def upperMass (lo hi mass : ℝ) : ℝ :=
  if lo = 0 then 1 else (hi * mass) / lo

private theorem sum_positive_eq_tv {I : Type*} [Fintype I] (p q : I → ℝ)
    (hsum : ∑ i, p i = ∑ i, q i) :
    (∑ i, max (p i - q i) 0) = totalVariation p q := by
  classical
  rw [total_variation_eq_sum_positive p q hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i ≤ p i
  · simp [h]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem between_with_mass {I : Type*} [Fintype I] (a b : I → ℝ)
    (hab : ∀ i, a i ≤ b i) (ha : ∑ i, a i ≤ 1) (hb : 1 ≤ ∑ i, b i) :
    ∃ r : I → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ ∑ i, r i = 1 := by
  rcases ha.lt_or_eq with hlt | heq
  · have gap : 0 < (∑ i, b i) - ∑ i, a i := sub_pos.mpr (hlt.trans_le hb)
    let t := (1 - ∑ i, a i) / ((∑ i, b i) - ∑ i, a i)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) gap.le
    have ht1 : t ≤ 1 := (div_le_one gap).2 (by linarith)
    refine ⟨fun i => a i + t * (b i - a i), fun i => ⟨?_, ?_⟩, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg ht0 (sub_nonneg.mpr (hab i)))
    · linarith [mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr (hab i))]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      dsimp [t]
      rw [div_mul_cancel₀ _ (ne_of_gt gap)]
      ring
  · exact ⟨a, fun i => ⟨le_rfl, hab i⟩, heq⟩

private theorem repair_box {I : Type*} [Fintype I] (a b high : I → ℝ)
    (hab : ∀ i, a i ≤ b i) (ha : ∑ i, a i ≤ 1) (hb : 1 ≤ ∑ i, b i)
    (hh : ∑ i, high i = 1) :
    ∃ r : I → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ (∑ i, r i = 1) ∧
      totalVariation high r ≤
        max (∑ i, max (a i - high i) 0) (∑ i, max (high i - b i) 0) := by
  let clip := fun i => max (a i) (min (high i) (b i))
  let deficit := ∑ i, max (a i - high i) 0
  let excess := ∑ i, max (high i - b i) 0
  have hclip i : a i ≤ clip i ∧ clip i ≤ b i :=
    ⟨le_max_left _ _, max_le (hab i) (min_le_right _ _)⟩
  have hclip_delta i :
      clip i = high i + max (a i - high i) 0 - max (high i - b i) 0 ∧
      |high i - clip i| = max (a i - high i) 0 + max (high i - b i) 0 := by
    by_cases hlow : high i ≤ a i
    · have hu := hlow.trans (hab i)
      simp only [clip, min_eq_left hu, max_eq_left hlow,
        max_eq_left (sub_nonneg.mpr hlow), max_eq_right (sub_nonpos.mpr hu),
        abs_of_nonpos (sub_nonpos.mpr hlow), sub_zero, add_zero]
      constructor <;> ring
    · have hl := le_of_not_ge hlow
      by_cases hu : b i ≤ high i
      · simp only [clip, min_eq_right hu, max_eq_right (hab i),
          max_eq_right (sub_nonpos.mpr hl), max_eq_left (sub_nonneg.mpr hu),
          abs_of_nonneg (sub_nonneg.mpr hu), add_zero, zero_add]
        exact ⟨by ring, trivial⟩
      · have hu' := le_of_not_ge hu
        simp [clip, min_eq_left hu', max_eq_right hl, max_eq_right (sub_nonpos.mpr hl),
          max_eq_right (sub_nonpos.mpr hu')]
  have clip_mass : ∑ i, clip i = 1 + deficit - excess := by
    simp only [fun i => (hclip_delta i).1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hh, deficit, excess]
  have clip_cost : ∑ i, |high i - clip i| = deficit + excess := by
    simp only [fun i => (hclip_delta i).2, Finset.sum_add_distrib, deficit, excess]
  have correct : ∃ r : I → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ (∑ i, r i = 1) ∧
      (∑ i, |clip i - r i|) = |deficit - excess| := by
    by_cases hmass : (∑ i, clip i) ≤ 1
    · obtain ⟨r, hr, hrMass⟩ :=
        between_with_mass clip b (fun i => (hclip i).2) hmass hb
      refine ⟨r, fun i => ⟨(hclip i).1.trans (hr i).1, (hr i).2⟩, hrMass, ?_⟩
      simp only [fun i => abs_of_nonpos (sub_nonpos.mpr (hr i).1)]
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hrMass, clip_mass,
        abs_of_nonpos (by linarith)]
      ring
    · obtain ⟨r, hr, hrMass⟩ :=
        between_with_mass a clip (fun i => (hclip i).1) ha (le_of_not_ge hmass)
      refine ⟨r, fun i => ⟨(hr i).1, (hr i).2.trans (hclip i).2⟩, hrMass, ?_⟩
      simp only [fun i => abs_of_nonneg (sub_nonneg.mpr (hr i).2)]
      rw [Finset.sum_sub_distrib, hrMass, clip_mass, abs_of_nonneg (by linarith)]
      ring
  obtain ⟨r, hr, hrMass, hrCost⟩ := correct
  refine ⟨r, hr, hrMass, ?_⟩
  change totalVariation high r ≤ max deficit excess
  have hcost : (∑ i, |high i - r i|) ≤ deficit + excess + |deficit - excess| := calc
    _ ≤ ∑ i, (|high i - clip i| + |clip i - r i|) := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_sub_le _ _ _
    _ = _ := by rw [Finset.sum_add_distrib, clip_cost, hrCost]
  unfold totalVariation
  rcases le_total deficit excess with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)] at *
    linarith
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)] at *
    linarith

/-- An admissible shared channel can approximate the high law within the prescribed total
variation exactly when the budget covers both summed defects. The infimum is attained. -/
theorem within_budget_iff {I : Type*} [Fintype I] (high low : I → ℝ)
    (high_law : ProbabilityLaw high) (low_law : ProbabilityLaw low)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (ordered : lo < hi) (hhi : hi ≤ 1) (budget : ℝ) :
    (∃ (reference : I → ℝ) (pL pH : ℝ) (zero one : I → ℝ),
      lo ≤ pL ∧ pL ≤ pH ∧ pH ≤ hi ∧ ProbabilityLaw zero ∧ ProbabilityLaw one ∧
      (∀ i, reference i = mix pH zero one i) ∧ (∀ i, low i = mix pL zero one i) ∧
      totalVariation high reference ≤ budget) ↔
    max (∑ i, max (lowerMass lo hi (low i) - high i) 0)
        (∑ i, max (high i - upperMass lo hi (low i)) 0) ≤ budget := by
  let a i := lowerMass lo hi (low i)
  let b i := upperMass lo hi (low i)
  have lo_lt_one : lo < 1 := ordered.trans_le hhi
  have lower_pos : 0 < 1 - lo := sub_pos.mpr lo_lt_one
  have low_nonneg i : 0 ≤ low i := low_law.1 i
  have a_nonneg i : 0 ≤ a i := div_nonneg (mul_nonneg (by linarith) (low_nonneg i)) lower_pos.le
  have a_le_low i : a i ≤ low i := by
    apply (div_le_iff₀ lower_pos).2
    rw [mul_comm (low i)]
    exact mul_le_mul_of_nonneg_right (by linarith [ordered.le]) (low_nonneg i)
  classical
  have mass_le_one (p : I → ℝ) (hp : ProbabilityLaw p) i : p i ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)
  have low_le_b i : low i ≤ b i := by
    by_cases h : lo = 0
    · simpa [b, upperMass, h] using mass_le_one low low_law i
    · have pos : 0 < lo := lt_of_le_of_ne hlo (Ne.symm h)
      simp only [b, upperMass, ite_eq_right h]
      apply (le_div_iff₀ pos).2
      rw [mul_comm (low i)]
      exact mul_le_mul_of_nonneg_right ordered.le (low_nonneg i)
  have bounds_iff (p : I → ℝ) (hp : ProbabilityLaw p) :
      (∀ i, lo * p i ≤ hi * low i ∧ (1 - hi) * low i ≤ (1 - lo) * p i) ↔
      ∀ i, a i ≤ p i ∧ p i ≤ b i := by
    have high_bound i : lo * p i ≤ hi * low i ↔ p i ≤ b i := by
      by_cases h : lo = 0
      · simp [b, upperMass, h, mass_le_one p hp i, mul_nonneg (hlo.trans ordered.le) (low_nonneg i)]
      · have pos : 0 < lo := lt_of_le_of_ne hlo (Ne.symm h)
        simp only [b, upperMass, ite_eq_right h, le_div_iff₀ pos, mul_comm lo (p i)]
    constructor
    · intro h i
      refine ⟨?_, (high_bound i).1 (h i).1⟩
      apply (div_le_iff₀ lower_pos).2
      rw [mul_comm (p i)]
      exact (h i).2
    · intro h i
      refine ⟨(high_bound i).2 (h i).2, ?_⟩
      rw [mul_comm (1 - lo)]
      exact (div_le_iff₀ lower_pos).1 (h i).1
  change _ ↔ max (∑ i, max (a i - high i) 0) (∑ i, max (high i - b i) 0) ≤ budget
  constructor
  · rintro ⟨reference, pL, pH, zero, one, hL, hp, hH, hz, ho, href, hlow, hTV⟩
    have refLaw : ProbabilityLaw reference := by
      refine ⟨fun i => ?_, ?_⟩
      · rw [href i]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hH.trans hhi)) (hz.1 i))
          (mul_nonneg (hlo.trans (hL.trans hp)) (ho.1 i))
      · simp only [href, mix, Finset.sum_add_distrib, ← Finset.mul_sum, hz.2, ho.2, mul_one]
        ring
    have hbox := (bounds_iff reference refLaw).1 <|
      (feasible_iff reference low refLaw low_law lo hi hlo ordered hhi).1
        ⟨pL, pH, zero, one, hL, hp, hH, hz, ho, href, hlow⟩
    have eqTotal : ∑ i, high i = ∑ i, reference i := high_law.2.trans refLaw.2.symm
    have hsymm : totalVariation reference high = totalVariation high reference := by
      simp only [totalVariation, abs_sub_comm]
    apply max_le
    · calc
        _ ≤ ∑ i, max (reference i - high i) 0 :=
          Finset.sum_le_sum (fun i _ => max_le_max_right 0 (sub_le_sub_right (hbox i).1 _))
        _ = totalVariation reference high := sum_positive_eq_tv _ _ eqTotal.symm
        _ ≤ budget := hsymm ▸ hTV
    · calc
        _ ≤ ∑ i, max (high i - reference i) 0 :=
          Finset.sum_le_sum (fun i _ => max_le_max_right 0 (sub_le_sub_left (hbox i).2 _))
        _ = totalVariation high reference := sum_positive_eq_tv _ _ eqTotal
        _ ≤ budget := hTV
  · intro h
    have ha : ∑ i, a i ≤ 1 := low_law.2 ▸ Finset.sum_le_sum (fun i _ => a_le_low i)
    have hb : 1 ≤ ∑ i, b i := low_law.2 ▸ Finset.sum_le_sum (fun i _ => low_le_b i)
    obtain ⟨reference, hbox, hsum, hTV⟩ := repair_box a b high
      (fun i => (a_le_low i).trans (low_le_b i)) ha hb high_law.2
    have refLaw : ProbabilityLaw reference := ⟨fun i => (a_nonneg i).trans (hbox i).1, hsum⟩
    obtain ⟨pL, pH, zero, one, hL, hp, hH, hz, ho, href, hlow⟩ :=
      (feasible_iff reference low refLaw low_law lo hi hlo ordered hhi).2 <|
        (bounds_iff reference refLaw).2 hbox
    exact ⟨reference, pL, pH, zero, one, hL, hp, hH, hz, ho, href, hlow, hTV.trans h⟩

end D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift
