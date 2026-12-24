/- GID: D5/S3/Analytic/Interpolation/SectorTimeGapPartition
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/SectorTimeGapPartition
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite support gaps above a cut improve the ordinary tail distance bound. -/

import D5.S3.Analytic.Interpolation.ProperTimeMomentStability

/-!
# Recovery with a gap partition

On an interval containing no carrier mass, the survival difference is affine.
Its slope contributes to the ordinary-tail distance at most a constant times
the uniform survival error. Sum over the gaps and use local energy below the cut.
-/

open MeasureTheory Set Filter

set_option autoImplicit false

noncomputable section

namespace D5.S3.Analytic.Interpolation.SectorTimeGapPartition
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.ProperTimeMomentStability
  (local_abs_tail_le weightedTail_eq_tail_inverse)

private theorem stopLoss_sub_on_gap {a b l r t : ℝ}
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ]
    (hgap : μ (Subtype.val ⁻¹' Ioo l r) = 0) (hlt : l ≤ t) (htr : t ≤ r) :
    stopLoss μ l - stopLoss μ t = (t - l) * tail μ l := by
  have hAvoid : ∀ᵐ x ∂μ, x ∉ Subtype.val ⁻¹' Ioo l r :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hgap)
  unfold stopLoss tail
  rw [← integral_sub (stopLoss_slice_integrable μ l) (stopLoss_slice_integrable μ t),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hAvoid] with x hx
  by_cases hxl : x.1 ≤ l
  · rw [step, ite_eq_right (not_lt.mpr hxl), mul_zero, max_eq_right (sub_nonpos.mpr hxl),
      max_eq_right (sub_nonpos.mpr (hxl.trans hlt)), sub_self]
  · have hlx : l < x.1 := lt_of_not_ge hxl
    have hrx : r ≤ x.1 := le_of_not_gt (fun hxr => hx ⟨hlx, hxr⟩)
    rw [step, ite_eq_left hlx, mul_one, max_eq_left (sub_nonneg.mpr hlx.le),
      max_eq_left (sub_nonneg.mpr (htr.trans hrx))]
    ring

private theorem tail_constant_on_gap {a b l r t : ℝ}
    (μ : Measure (Icc a b)) (hgap : μ (Subtype.val ⁻¹' Ioo l r) = 0)
    (hlt : l ≤ t) (htr : t < r) :
    tail μ t = tail μ l := by
  have hAvoid : ∀ᵐ x ∂μ, x ∉ Subtype.val ⁻¹' Ioo l r :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hgap)
  apply integral_congr_ae
  filter_upwards [hAvoid] with x hx
  by_cases hxl : x.1 ≤ l
  · simp [step, not_lt.mpr hxl, not_lt.mpr (hxl.trans hlt)]
  · have hlx : l < x.1 := lt_of_not_ge hxl
    have hrx : r ≤ x.1 := le_of_not_gt (fun hxr => hx ⟨hlx, hxr⟩)
    simp [step, hlx, htr.trans_le hrx]

private theorem gap_tail_area_le {a b l r ε : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (hlr : l ≤ r) (hrb : r ≤ b)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Subtype.val ⁻¹' Ioo l r) = 0) (hν : ν (Subtype.val ⁻¹' Ioo l r) = 0)
    (hobs : ∀ t ∈ Icc l r, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc l r, |tail μ t - tail ν t|) ≤ 2 * b * ε := by
  have : IsFiniteMeasure (inverseMeasure μ) := finite_inverseMeasure ha μ
  have : IsFiniteMeasure (inverseMeasure ν) := finite_inverseMeasure ha ν
  have hNullμ : inverseMeasure μ (Subtype.val ⁻¹' Ioo l r) = 0 :=
    withDensity_absolutelyContinuous μ _ hμ
  have hNullν : inverseMeasure ν (Subtype.val ⁻¹' Ioo l r) = 0 :=
    withDensity_absolutelyContinuous ν _ hν
  have hμSlope := stopLoss_sub_on_gap (inverseMeasure μ) hNullμ hlr le_rfl
  have hνSlope := stopLoss_sub_on_gap (inverseMeasure ν) hNullν hlr le_rfl
  simp only [survival_eq ha, ← weightedTail_eq_tail_inverse ha] at hμSlope hνSlope
  have hSlope : (r - l) * (weightedTail μ l - weightedTail ν l) =
      (survival μ l - survival ν l) - (survival μ r - survival ν r) := by
    linarith only [hμSlope, hνSlope]
  have hTail := calc
    (r - l) * (tail μ l - tail ν l) =
        (r - l) * (survival μ l - survival ν l) +
          l * ((r - l) * (weightedTail μ l - weightedTail ν l)) := by
        rw [tail_decomposition ha μ, tail_decomposition ha ν]
        ring
    _ = r * (survival μ l - survival ν l) - l * (survival μ r - survival ν r) := by
        rw [hSlope]
        ring
  have he : 0 ≤ ε := (abs_nonneg _).trans (hobs l ⟨le_rfl, hlr⟩)
  have hl : 0 ≤ l := ha.le.trans hal
  have hr : 0 ≤ r := hl.trans hlr
  calc
    _ = ∫ t in Ico l r, |tail μ t - tail ν t| := integral_Icc_eq_integral_Ico
    _ = ∫ _t in Ico l r, |tail μ l - tail ν l| := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      change |tail μ t - tail ν t| = |tail μ l - tail ν l|
      rw [tail_constant_on_gap μ hμ ht.1 ht.2, tail_constant_on_gap ν hν ht.1 ht.2]
    _ = |(r - l) * (tail μ l - tail ν l)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlr)]
      simp [Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
    _ ≤ _ := by
      rw [hTail]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hl]
      have hL := mul_le_mul_of_nonneg_left (hobs l ⟨le_rfl, hlr⟩) hr
      have hR := mul_le_mul_of_nonneg_left (hobs r ⟨hlr, le_rfl⟩) hl
      have hB := mul_le_mul_of_nonneg_right (add_le_add hrb (hlr.trans hrb)) he
      linarith only [hL, hR, hB]

private theorem intervalIntegrable_abs_tail {a b l r : ℝ}
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hlr : l ≤ r) :
    IntervalIntegrable (fun t => |tail μ t - tail ν t|) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
  have : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by simp [Real.volume_Icc]⟩
  have hMeas := continuous_abs.measurable.comp ((tail_measurable μ).sub (tail_measurable ν))
  apply Integrable.of_bound hMeas.aestronglyMeasurable 1
  filter_upwards with t
  change ‖|tail μ t - tail ν t|‖ ≤ 1
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact abs_le.mpr ⟨by linarith [tail_nonneg μ t, tail_le ν t, show ν.real univ = 1 by simp],
    by linarith [tail_nonneg ν t, tail_le μ t, show μ.real univ = 1 by simp]⟩

private theorem partition_tail_area_le {a b cut ε : ℝ} (ha : 0 < a) (hac : a ≤ cut)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N : ℕ) (endpoint : ℕ → ℝ) (hmono : Monotone endpoint)
    (hfirst : endpoint 0 = cut) (hlast : endpoint N = b)
    (hμ : ∀ i < N, μ (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hν : ∀ i < N, ν (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hobs : ∀ t ∈ Icc cut b, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc cut b, |tail μ t - tail ν t|) ≤ N * (2 * b * ε) := by
  let f (t : ℝ) := |tail μ t - tail ν t|
  have hStart (i : ℕ) : cut ≤ endpoint i := hfirst ▸ hmono (Nat.zero_le i)
  have hEnd {i : ℕ} (hi : i ≤ N) : endpoint i ≤ b := hlast ▸ hmono hi
  have hByIndex (i : ℕ) (hi : i ≤ N) :
      (∫ t in cut..endpoint i, f t) ≤ i * (2 * b * ε) := by
    induction i with
    | zero => simp [hfirst]
    | succ i ih =>
      have hLt : i < N := hi
      have hLe := hmono i.le_succ
      have hGap := gap_tail_area_le ha (hac.trans (hStart i)) hLe (hEnd hi)
        μ ν (hμ i hLt) (hν i hLt)
        (fun t ht => hobs t ⟨(hStart i).trans ht.1, ht.2.trans (hEnd hi)⟩)
      have hGapInt :
          (∫ t in endpoint i..endpoint (i + 1), f t) ≤
              2 * b * ε := by
        rw [intervalIntegral.integral_of_le hLe, ← integral_Icc_eq_integral_Ioc]
        exact hGap
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_tail μ ν (hStart i))
        (intervalIntegrable_abs_tail μ ν hLe), Nat.cast_succ]
      have hPrior := ih (Nat.le_of_lt hLt)
      linarith only [hPrior, hGapInt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ((hStart N).trans_eq hlast)]
  simpa only [hlast] using hByIndex N le_rfl

private theorem weighted_tail_near_area_le {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut) (hcb : cut ≤ b) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) :
    IntegrableOn (fun t => |weightedTail μ t - weightedTail ν t|) (Icc a cut) ∧
      (∫ t in Icc a cut, |weightedTail μ t - weightedTail ν t|) ≤
        Real.sqrt ((cut - a) * (2 * ε / a)) := by
  let μ' := inverseMeasure μ
  let ν' := inverseMeasure ν
  have : IsFiniteMeasure μ' := finite_inverseMeasure ha μ
  have : IsFiniteMeasure ν' := finite_inverseMeasure ha ν
  let d (t : ℝ) := tail μ' t - tail ν' t
  let m := μ'.real univ + ν'.real univ
  have hMeas : Measurable d := (tail_measurable μ').sub (tail_measurable ν')
  have hD (t : ℝ) : |d t| ≤ m := by
    dsimp [d,m]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (tail_nonneg μ' t), abs_of_nonneg (tail_nonneg ν' t)]
      exact add_le_add (tail_le μ' t) (tail_le ν' t))
  have hFinite (l r : ℝ) : IsFiniteMeasure (volume.restrict (Icc l r)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have : IsFiniteMeasure (volume.restrict (Icc a cut)) := hFinite a cut
  have : IsFiniteMeasure (volume.restrict (Icc 0 b)) := hFinite 0 b
  have hAbs : IntegrableOn (fun t => |d t|) (Icc a cut) := by
    refine Integrable.of_bound (continuous_abs.measurable.comp hMeas).aestronglyMeasurable
      m (ae_of_all _ fun t => ?_)
    simpa [Real.norm_eq_abs] using hD t
  have hSq : IntegrableOn (fun t => d t ^ 2) (Icc 0 b) := by
    refine Integrable.of_bound (hMeas.pow_const _).aestronglyMeasurable
      (m ^ 2) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (d t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD t) _
  have hEq (t : ℝ) : weightedTail μ t - weightedTail ν t = d t := by
    simp only [weightedTail_eq_tail_inverse ha, d, μ', ν']
  have hEnergy : (∫ t in Icc a cut, d t ^ 2) ≤ 2 * ε / a := by
    refine (setIntegral_mono_set hSq (ae_of_all _ fun t => sq_nonneg (d t)) ?_).trans ?_
    · exact ae_of_all _ (Icc_subset_Icc ha.le hcb)
    · simpa only [hEq] using survival_energy_le ha he μ ν hobs
  simpa only [hEq] using And.intro hAbs (local_abs_tail_le hac μ' ν' hEnergy)

/-- Away from a cut, a finite gap partition replaces the square-root estimate
by a linear error charge per gap. -/
theorem tail_area_le_of_gap_partition {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N : ℕ) (endpoint : ℕ → ℝ) (hmono : Monotone endpoint)
    (hfirst : endpoint 0 = cut) (hlast : endpoint N = b)
    (hμ : ∀ i < N, μ (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hν : ∀ i < N, ν (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc a b, |tail μ t - tail ν t|) ≤
      (cut - a) * ε + cut * Real.sqrt ((cut - a) * (2 * ε / a)) + N * (2 * b * ε) := by
  have hcb : cut ≤ b := hfirst ▸ hlast ▸ hmono (Nat.zero_le N)
  have he : 0 ≤ ε := (abs_nonneg _).trans (hobs a ⟨le_rfl, hac.trans hcb⟩)
  have hNearObs (t : ℝ) (ht : t ∈ Icc a cut) := hobs t ⟨ht.1, ht.2.trans hcb⟩
  obtain ⟨hWeightInt, hWeight⟩ := weighted_tail_near_area_le ha hac hcb he μ ν hobs
  have hNearInt := intervalIntegrable_abs_tail μ ν hac
  have hFarInt := intervalIntegrable_abs_tail μ ν hcb
  have hFar := partition_tail_area_le ha hac μ ν N endpoint hmono hfirst hlast hμ hν
    (fun t ht => hobs t ⟨hac.trans ht.1, ht.2⟩)
  have hc : 0 ≤ cut := ha.le.trans hac
  have hNear : (∫ t in Icc a cut, |tail μ t - tail ν t|) ≤
      (cut - a) * ε + cut * Real.sqrt ((cut - a) * (2 * ε / a)) := by
    calc
      _ ≤ ∫ t in Icc a cut, ε + cut * |weightedTail μ t - weightedTail ν t| := by
        refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp hNearInt)
          ((by simp : IntegrableOn (fun _ : ℝ => ε) (Icc a cut) volume).add
            (show IntegrableOn (fun t => cut * |weightedTail μ t - weightedTail ν t|)
              (Icc a cut) volume from hWeightInt.const_mul cut)) measurableSet_Icc ?_
        intro t ht
        rw [tail_decomposition ha μ t, tail_decomposition ha ν t]
        rw [show survival μ t + t * weightedTail μ t - (survival ν t + t * weightedTail ν t)
          = (survival μ t - survival ν t) + t * (weightedTail μ t - weightedTail ν t) by ring]
        refine (abs_add_le ..).trans (add_le_add (hNearObs t ht) ?_)
        rw [abs_mul, abs_of_nonneg (ha.le.trans ht.1)]
        exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = (cut - a) * ε + cut * ∫ t in Icc a cut, |weightedTail μ t - weightedTail ν t| := by
        rw [integral_add (by simp) (hWeightInt.const_mul cut),
          integral_const_mul]
        simp [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hac)]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hWeight hc) _
  have hSplit :
      (∫ t in Icc a b, |tail μ t - tail ν t|) =
        (∫ t in Icc a cut, |tail μ t - tail ν t|) + ∫ t in Icc cut b, |tail μ t - tail ν t| := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hac.trans hcb),
      ← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le hcb,
      intervalIntegral.integral_add_adjacent_intervals hNearInt hFarInt]
  rw [hSplit]
  linarith only [hNear, hFar]

end D5.S3.Analytic.Interpolation.SectorTimeGapPartition
