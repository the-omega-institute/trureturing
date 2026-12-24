/- GID: D5/S3/Analytic/Interpolation/RelativeTripleRecovery
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/RelativeTripleRecovery
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Separated triples give recovery lower bounds within relative measure bounds. -/

import D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Recovery lower bounds around a fixed probability

A common residual measure permits disjoint-triple perturbations while both laws
remain between fixed multiples of the reference probability.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace D5.S3.Analytic.Interpolation.RelativeTripleRecovery

open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.SeparatedTripleRecovery

set_option autoImplicit false

private theorem symmetric_redistribution {X : Type*} [MeasurableSpace X]
    (Q P N : Measure X) [IsProbabilityMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure N]
    {η : ℝ≥0∞} (hη : η ≤ 1) (hdom : P + N ≤ η • Q) (hmass : P univ = N univ) :
    ∃ R A B : Measure X, IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      R + (P + N) = Q ∧ A = R + (P + P) ∧ B = R + (N + N) ∧
      (1 - η) • Q ≤ A ∧ A ≤ (1 + η) • Q ∧
      (1 - η) • Q ≤ B ∧ B ≤ (1 + η) • Q := by
  have hηQ : η • Q ≤ Q := by
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' hη
  have hCut : P + N ≤ Q := hdom.trans hηQ
  let R := Q - (P + N)
  have hR : R + (P + N) = Q := Measure.sub_add_cancel_of_le hCut
  have hLow : (1 - η) • Q ≤ R := by
    apply Measure.le_of_add_le_add_left (μ := P + N)
    calc
      P + N + (1 - η) • Q ≤ η • Q + (1 - η) • Q := add_le_add_left hdom _
      _ = Q := by rw [← add_smul, add_comm η, tsub_add_cancel_of_le hη, one_smul]
      _ = P + N + R := by rw [add_comm (P + N), hR]
  have hPos : IsProbabilityMeasure (R + (P + P)) := by
    apply isProbabilityMeasure_iff.2
    simpa only [Measure.add_apply, hmass, measure_univ] using
      congrArg (fun μ : Measure X => μ univ) hR
  have hNeg : IsProbabilityMeasure (R + (N + N)) := by
    apply isProbabilityMeasure_iff.2
    simpa only [Measure.add_apply, hmass, measure_univ] using
      congrArg (fun μ : Measure X => μ univ) hR
  have hPlus : Q + (P + N) ≤ (1 + η) • Q := by
    rw [add_smul, one_smul]
    exact add_le_add_right hdom _
  have hP : P ≤ P + N := Measure.le_add_right le_rfl
  have hN : N ≤ P + N := Measure.le_add_left le_rfl
  have hPA : R + (P + P) ≤ Q + (P + N) := by
    rw [← hR]
    calc
      _ ≤ R + ((P + N) + (P + N)) :=
        add_le_add_right (add_le_add hP hP) _
      _ = _ := by ac_rfl
  have hNB : R + (N + N) ≤ Q + (P + N) := by
    rw [← hR]
    calc
      _ ≤ R + ((P + N) + (P + N)) :=
        add_le_add_right (add_le_add hN hN) _
      _ = _ := by ac_rfl
  exact ⟨R, _, _, hPos, hNeg, hR, rfl, rfl,
    hLow.trans (Measure.le_add_right le_rfl), hPA.trans hPlus,
    hLow.trans (Measure.le_add_right le_rfl), hNB.trans hPlus⟩

private theorem symmetric_redistribution_integral {X : Type*} [MeasurableSpace X]
    (Q P N : Measure X) [IsProbabilityMeasure Q] [IsFiniteMeasure P] [IsFiniteMeasure N]
    {η : ℝ≥0∞} (hη : η ≤ 1) (hdom : P + N ≤ η • Q) (hmass : P univ = N univ) :
    ∃ A B : Measure X, IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      (1 - η) • Q ≤ A ∧ A ≤ (1 + η) • Q ∧
      (1 - η) • Q ≤ B ∧ B ≤ (1 + η) • Q ∧
      ∀ f : X → ℝ, Integrable f Q →
        (∫ x, f x ∂A) - (∫ x, f x ∂B) = 2 * ((∫ x, f x ∂P) - (∫ x, f x ∂N)) := by
  obtain ⟨R, A, B, hA, hB, hR, rfl, rfl, hAl, hAu, hBl, hBu⟩ :=
    symmetric_redistribution Q P N hη hdom hmass
  refine ⟨_, _, hA, hB, hAl, hAu, hBl, hBu, ?_⟩
  intro f hf
  have hηQ : η • Q ≤ Q := by
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' hη
  have hCut : P + N ≤ Q := hdom.trans hηQ
  have hRInt := hf.mono_measure (show R ≤ Q from hR ▸ Measure.le_add_right le_rfl)
  have hPInt := hf.mono_measure (((show P ≤ P + N from Measure.le_add_right le_rfl)).trans hCut)
  have hNInt := hf.mono_measure (((show N ≤ P + N from Measure.le_add_left le_rfl)).trans hCut)
  rw [integral_add_measure hRInt (hPInt.add_measure hPInt),
    integral_add_measure hRInt (hNInt.add_measure hNInt),
    integral_add_measure hPInt hPInt, integral_add_measure hNInt hNInt]
  ring

/-- The same disjoint cells witness a lower bound for laws comparable to a reference measure. -/
theorem exists_relative_recovery_pair_of_separated_triples {I : Type*} {a b ε : ℝ}
    (ha : 0 < a) (he : 0 ≤ ε) (Q : Measure (Icc a b)) [IsProbabilityMeasure Q]
    {η : ℝ≥0∞} (hη : η ≤ 1)
    (cells : Finset I) (mass width : I → ℝ) (u v w : I → Icc a b)
    (hm : ∀ i ∈ cells, 0 ≤ mass i)
    (hwidth : ∀ i ∈ cells, 0 < width i ∧ width i / 8 ≤ (v i).1 - (u i).1 ∧
      width i / 8 ≤ (w i).1 - (v i).1 ∧ (w i).1 - (u i).1 ≤ width i)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells,
      2 * (mass i * (((w i).1 - (v i).1) * ((v i).1 - (u i).1) /
        ((w i).1 - (u i).1) / (v i).1)) ≤ ε)
    (hdom : finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i)) +
      finiteMixture cells mass (fun i => Measure.dirac (v i)) ≤ η • Q)
    (weight : ℝ → ℝ) (lowerWeight : I → ℝ)
    (hWeight : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1))
    (hLower : ∀ i ∈ cells, 0 ≤ lowerWeight i ∧
      ∀ t ∈ Ico (u i).1 (w i).1, lowerWeight i ≤ weight t) :
    ∃ Q₁ Q₂ : Measure (Icc a b),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      (1 - η) • Q ≤ Q₁ ∧ Q₁ ≤ (1 + η) • Q ∧
      (1 - η) • Q ≤ Q₂ ∧ Q₂ ≤ (1 + η) • Q ∧
      (∀ t : ℝ, |survival Q₁ t - survival Q₂ t| ≤ ε) ∧
      IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t| * weight t) (Icc a b) ∧
      2 * (∑ i ∈ cells, mass i * (lowerWeight i * (a * width i / (32 * b)))) ≤
        ∫ t in Icc a b, |tail Q₁ t - tail Q₂ t| * weight t := by
  let P := finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))
  let N := finiteMixture cells mass (fun i => Measure.dirac (v i))
  have hl (i : I) (hi : i ∈ cells) : (u i).1 < (v i).1 := by
    linarith only [(hwidth i hi).1, (hwidth i hi).2.1]
  have hr (i : I) (hi : i ∈ cells) : (v i).1 < (w i).1 := by
    linarith only [(hwidth i hi).1, (hwidth i hi).2.2.1]
  have hPtotal : P univ = ENNReal.ofReal (∑ i ∈ cells, mass i) :=
    finiteMixture_univ cells mass _ hm (fun i hi => by
      have := endpointLaw_probability ha (hl i hi) (hr i hi)
      exact measure_univ)
  have hNtotal : N univ = ENNReal.ofReal (∑ i ∈ cells, mass i) :=
    finiteMixture_univ cells mass _ hm (fun _ _ => measure_univ)
  have : IsFiniteMeasure P := ⟨by rw [hPtotal]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure N := ⟨by rw [hNtotal]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hlo₁, hhi₁, hlo₂, hhi₂, hDiff⟩ :=
    symmetric_redistribution_integral Q P N hη hdom (hPtotal.trans hNtotal.symm)
  have hSurvival (t : ℝ) : survival Q₁ t - survival Q₂ t = 2 * (survival P t - survival N t) := by
    apply hDiff
    have hMeas : Measurable (fun x : Icc a b => max (1 - t / x.1) 0) :=
      (measurable_const.sub (measurable_const.div measurable_subtype_coe)).max measurable_const
    exact Integrable.of_bound hMeas.aestronglyMeasurable (1 + |t| / a)
      (Filter.Eventually.of_forall fun x => by
      have hx : 0 < x.1 := ha.trans_le x.2.1
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      apply max_le
      · have hDiv : |t| / x.1 ≤ |t| / a := div_le_div_of_nonneg_left (abs_nonneg _) ha x.2.1
        have hAbs : -(t / x.1) ≤ |t| / x.1 := by
          simpa only [neg_div] using div_le_div_of_nonneg_right (neg_le_abs t) hx.le
        linarith
      · positivity)
  have hTail (t : ℝ) : tail Q₁ t - tail Q₂ t = 2 * (tail P t - tail N t) := by
    apply hDiff
    have hMeas : Measurable (fun x : Icc a b => step t x.1) :=
      measurable_step measurable_const measurable_subtype_coe
    refine Integrable.of_bound hMeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (step_nonneg _ _)]
    exact step_le_one _ _
  have hsepOpen : (cells : Set I).PairwiseDisjoint (fun i => Ioo (u i).1 (w i).1) :=
    fun _ hi _ hj hne => (hsep hi hj hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  have hSurv := survival_of_disjoint_cells_le ha (by positivity : 0 ≤ ε/2) cells mass u v w hm hl hr
    hsepOpen (fun i hi => (le_div_iff₀ (by norm_num)).2 (by linarith only [hpeak i hi]))
  obtain ⟨hInt, hArea⟩ := weighted_tail_of_disjoint_cells ha cells mass u v w weight hm hl hr hsep hWeight
  have hScale (t : ℝ) : |tail Q₁ t - tail Q₂ t| * weight t =
      2 * (|tail P t - tail N t| * weight t) := by
    rw [hTail, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, hlo₁, hhi₁, hlo₂, hhi₂, ?_, ?_, ?_⟩
  · intro t
    rw [hSurvival, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := hSurv t
    change |survival P t - survival N t| ≤ ε / 2 at h
    linarith
  · simp_rw [hScale]
    exact hInt.const_mul 2
  · simp_rw [hScale]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change _ ≤ ∫ t in Icc a b, |tail P t - tail N t| * weight t
    rw [hArea]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hd, hL, hR, hW⟩ := hwidth i hi
    obtain ⟨hj, hj'⟩ := hLower i hi
    exact mul_le_mul_of_nonneg_left
      (cell_weighted_area_lb ha hd hL hR hW hj (hWeight i hi) hj') (hm i hi)

end D5.S3.Analytic.Interpolation.RelativeTripleRecovery
