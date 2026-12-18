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
open D5.S3.Analytic.Interpolation.ProperTimeMomentStability (local_energy_le weightedTail_eq_tail_inverse)

private theorem stopLoss_sub_on_gap {a b l r t : ℝ}
    (μ : Measure (Icc a b)) [IsFiniteMeasure μ]
    (hgap : μ (Subtype.val ⁻¹' Ioo l r) = 0) (hlt : l ≤ t) (htr : t ≤ r) :
    stopLoss μ l - stopLoss μ t = (t - l) * tail μ l := by
  have hAvoid : ∀ᵐ x ∂μ, x ∉ Subtype.val ⁻¹' Ioo l r := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hgap)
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

private theorem gap_slope_bound {a b l r ε : ℝ} (ha : 0 < a)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Subtype.val ⁻¹' Ioo l r) = 0) (hν : ν (Subtype.val ⁻¹' Ioo l r) = 0)
    (hlr : l ≤ r) (hl : |survival μ l - survival ν l| ≤ ε)
    (hr : |survival μ r - survival ν r| ≤ ε) :
    (r - l) * |weightedTail μ l - weightedTail ν l| ≤ 2 * ε := by
  have finμ := finite_inverseMeasure ha μ
  have finν := finite_inverseMeasure ha ν
  have null_μ :
      inverseMeasure μ (Subtype.val ⁻¹' Ioo l r) = 0 :=
    withDensity_absolutelyContinuous μ _ hμ
  have null_ν :
      inverseMeasure ν (Subtype.val ⁻¹' Ioo l r) = 0 :=
    withDensity_absolutelyContinuous ν _ hν
  have slope_μ := stopLoss_sub_on_gap (inverseMeasure μ) null_μ hlr le_rfl
  have slope_ν := stopLoss_sub_on_gap (inverseMeasure ν) null_ν hlr le_rfl
  simp only [survival_eq ha, ← weightedTail_eq_tail_inverse ha]
    at slope_μ slope_ν
  calc
    _ = |(r - l) * (weightedTail μ l - weightedTail ν l)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlr)]
    _ = |(survival μ l - survival ν l) - (survival μ r - survival ν r)| := by
      congr 1
      linarith only [slope_μ, slope_ν]
    _ ≤ 2 * ε := (abs_sub _ _).trans (by linarith)

private theorem gap_tail_area_le {a b l r ε : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (hlr : l ≤ r) (hrb : r ≤ b)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Subtype.val ⁻¹' Ioo l r) = 0) (hν : ν (Subtype.val ⁻¹' Ioo l r) = 0)
    (hobs : ∀ t ∈ Icc l r, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc l r, |tail μ t - tail ν t|) ≤ (r - l) * ε + 2 * b * ε := by
  let d := |weightedTail μ l - weightedTail ν l|
  have hsl := gap_slope_bound ha μ ν hμ hν hlr (hobs _ ⟨le_rfl, hlr⟩)
    (hobs _ ⟨hlr, le_rfl⟩)
  have hf : IntegrableOn (fun t => |tail μ t - tail ν t|) (Ico l r) := by
    have : IsFiniteMeasure (volume.restrict (Ico l r)) := ⟨by simp [Real.volume_Ico]⟩
    apply Integrable.of_bound
      (continuous_abs.measurable.comp ((tail_measurable μ).sub (tail_measurable ν))).aestronglyMeasurable 1
    filter_upwards with t
    change ‖|tail μ t - tail ν t|‖ ≤ 1
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hμ₁ : tail μ t ≤ 1 := (tail_le μ t).trans_eq (by simp)
    have hν₁ : tail ν t ≤ 1 := (tail_le ν t).trans_eq (by simp)
    exact abs_le.mpr ⟨by linarith [tail_nonneg μ t], by linarith [tail_nonneg ν t]⟩
  calc
    _ = ∫ t in Ico l r, |tail μ t - tail ν t| := integral_Icc_eq_integral_Ico
    _ ≤ ∫ _t in Ico l r, ε + b * d := by
      apply setIntegral_mono_on hf (by apply integrableOn_const <;> simp [Real.volume_Ico])
        measurableSet_Ico
      intro t ht
      have cμ := tail_constant_on_gap μ hμ ht.1 ht.2
      have cν := tail_constant_on_gap ν hν ht.1 ht.2
      rw [cμ, cν, tail_decomposition ha μ l, tail_decomposition ha ν l]
      rw [show survival μ l + l * weightedTail μ l - (survival ν l + l * weightedTail ν l)
        = (survival μ l - survival ν l) + l * (weightedTail μ l - weightedTail ν l) by ring]
      refine (abs_add_le ..).trans (add_le_add (hobs _ ⟨le_rfl, hlr⟩) ?_)
      rw [abs_mul, abs_of_nonneg (ha.le.trans hal)]
      exact mul_le_mul_of_nonneg_right (hlr.trans hrb)
        (abs_nonneg _)
    _ = (r - l) * (ε + b * d) := by
      simp [Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
    _ = (r - l) * ε + b * ((r - l) * d) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsl (ha.le.trans (hal.trans (hlr.trans hrb)))
      dsimp [d]
      linarith only [h]

private theorem intervalIntegrable_abs_tail {a b l r : ℝ}
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hlr : l ≤ r) :
    IntervalIntegrable (fun t => |tail μ t - tail ν t|) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
  have : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by simp [Real.volume_Icc]⟩
  apply Integrable.of_bound
    (continuous_abs.measurable.comp ((tail_measurable μ).sub (tail_measurable ν))).aestronglyMeasurable 1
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
    (∫ t in Icc cut b, |tail μ t - tail ν t|) ≤ (b - cut) * ε + N * (2 * b * ε) := by
  let f (t : ℝ) := |tail μ t - tail ν t|
  have hStart (i : ℕ) : cut ≤ endpoint i := hfirst ▸ hmono (Nat.zero_le i)
  have hEnd {i : ℕ} (hi : i ≤ N) : endpoint i ≤ b := hlast ▸ hmono hi
  have hByIndex (i : ℕ) (hi : i ≤ N) :
      (∫ t in cut..endpoint i, f t) ≤ (endpoint i - cut) * ε + i * (2 * b * ε) := by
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
              (endpoint (i + 1) - endpoint i) * ε + 2 * b * ε := by
        rw [intervalIntegral.integral_of_le hLe, ← integral_Icc_eq_integral_Ioc]
        exact hGap
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_tail μ ν (hStart i)) (intervalIntegrable_abs_tail μ ν hLe), Nat.cast_succ]
      have hPrior := ih (Nat.le_of_lt hLt)
      linarith only [hPrior, hGapInt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ((hStart N).trans_eq hlast)]
  simpa only [hlast] using hByIndex N le_rfl

private theorem inverseMeasure_mass_le {a b : ℝ} (ha : 0 < a)
    (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] :
    (inverseMeasure μ).real univ ≤ a⁻¹ := by
  rw [← show (∫ _x : Icc a b, (1 : ℝ) ∂inverseMeasure μ) =
      (inverseMeasure μ).real univ by simp, integral_inverseMeasure ha]
  have hMeas : Measurable (fun x : Icc a b => x.1⁻¹) := by fun_prop
  have hBound (x : Icc a b) : x.1⁻¹ ≤ a⁻¹ :=
    (inv_le_inv₀ (ha.trans_le x.2.1) ha).2 x.2.1
  have hInv : Integrable (fun x : Icc a b => x.1⁻¹) μ := by
    refine Integrable.of_bound hMeas.aestronglyMeasurable a⁻¹ (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (inverse_nonneg ha x)]
    exact hBound x
  simpa using (integral_mono hInv (integrable_const a⁻¹) hBound)

private theorem weighted_tail_near_energy_le {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hobs : ∀ t ∈ Icc a cut, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc a cut, (weightedTail μ t - weightedTail ν t) ^ 2) ≤ ε * (4 * a⁻¹) := by
  let μ' := inverseMeasure μ
  let ν' := inverseMeasure ν
  have : IsFiniteMeasure μ' := finite_inverseMeasure ha μ
  have : IsFiniteMeasure ν' := finite_inverseMeasure ha ν
  have hm (t : ℝ) : tail μ' t ≤ a⁻¹ := (tail_le μ' t).trans (inverseMeasure_mass_le ha μ)
  have hn (t : ℝ) : tail ν' t ≤ a⁻¹ := (tail_le ν' t).trans (inverseMeasure_mass_le ha ν)
  have hd (t : ℝ) : |tail μ' t - tail ν' t| ≤ a⁻¹ :=
    abs_le.mpr ⟨by linarith [hn t, tail_nonneg μ' t], by linarith [hm t, tail_nonneg ν' t]⟩
  have hmCut : μ'.real (Subtype.val ⁻¹' Ioc a cut) ≤ a⁻¹ :=
    (measureReal_mono (subset_univ _)).trans (inverseMeasure_mass_le ha μ)
  have hnCut : ν'.real (Subtype.val ⁻¹' Ioc a cut) ≤ a⁻¹ :=
    (measureReal_mono (subset_univ _)).trans (inverseMeasure_mass_le ha ν)
  simp_rw [weightedTail_eq_tail_inverse ha]
  refine (local_energy_le hac μ' ν'
    (by simpa only [μ', ν', survival_eq ha] using hobs)).trans
    (mul_le_mul_of_nonneg_left ?_ he)
  linarith only [hd a, hd cut, hmCut, hnCut]

private theorem weighted_tail_near_area_le {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hobs : ∀ t ∈ Icc a cut, |survival μ t - survival ν t| ≤ ε) :
    IntegrableOn (fun t => |weightedTail μ t - weightedTail ν t|) (Icc a cut) ∧
      (∫ t in Icc a cut, |weightedTail μ t - weightedTail ν t|) ≤
      Real.sqrt ((cut - a) * (ε * (4 * a⁻¹))) := by
  let ρ := volume.restrict (Icc a cut)
  have : IsFiniteMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  let d (t : ℝ) := weightedTail μ t - weightedTail ν t
  have hD : d = fun t => tail (inverseMeasure μ) t - tail (inverseMeasure ν) t := by
    funext t
    simp [d, weightedTail_eq_tail_inverse ha]
  have : IsFiniteMeasure (inverseMeasure μ) := finite_inverseMeasure ha μ
  have : IsFiniteMeasure (inverseMeasure ν) := finite_inverseMeasure ha ν
  have hMeas : Measurable fun t => |d t| := by
    rw [hD]
    exact continuous_abs.measurable.comp ((tail_measurable _).sub (tail_measurable _))
  have hSq : Integrable (fun t => d t ^ 2) ρ := by
    refine Integrable.of_bound ?_ (a⁻¹ ^ 2) (ae_of_all _ (fun t => ?_))
    · rw [hD]
      exact (((tail_measurable _).sub (tail_measurable _)).pow_const _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (d t), hD]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have hm := (tail_le (inverseMeasure μ) t).trans (inverseMeasure_mass_le ha μ)
      have hn := (tail_le (inverseMeasure ν) t).trans (inverseMeasure_mass_le ha ν)
      exact abs_le.mpr ⟨by linarith [tail_nonneg (inverseMeasure μ) t],
        by linarith [tail_nonneg (inverseMeasure ν) t]⟩
  have hLp : MemLp (fun t => |d t|) 2 ρ :=
    (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using hSq)
  have hLen : ρ.real univ = cut - a := by
    simp [ρ, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hac)]
  have hHolder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ρ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ρ) hHolder
    (ae_of_all _ (fun t => abs_nonneg (d t))) (ae_of_all _ (fun _ => zero_le_one))
    (by simpa using hLp) (by simpa using hOne)
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, smul_eq_mul, hLen,
    ← Real.sqrt_eq_rpow] at h
  refine ⟨hLp.integrable (by norm_num), h.trans ?_⟩
  rw [← Real.sqrt_mul (integral_nonneg (fun t => sq_nonneg (d t))), mul_comm]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (weighted_tail_near_energy_le ha hac he μ ν hobs)
    (sub_nonneg.mpr hac))

/-- Away from a cut, a finite gap partition replaces the square-root estimate
by a linear error charge per gap. -/
theorem tail_area_le_of_gap_partition {a b cut ε : ℝ} (ha : 0 < a)
    (hac : a ≤ cut) (hcb : cut ≤ b) (he : 0 ≤ ε)
    (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N : ℕ) (endpoint : ℕ → ℝ) (hmono : Monotone endpoint)
    (hfirst : endpoint 0 = cut) (hlast : endpoint N = b)
    (hμ : ∀ i < N, μ (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hν : ∀ i < N, ν (Subtype.val ⁻¹' Ioo (endpoint i) (endpoint (i + 1))) = 0)
    (hobs : ∀ t ∈ Icc a b, |survival μ t - survival ν t| ≤ ε) :
    (∫ t in Icc a b, |tail μ t - tail ν t|) ≤
      (b - a) * ε + b * Real.sqrt ((cut - a) * (ε * (4 * a⁻¹))) + N * (2 * b * ε) := by
  have hNearObs (t : ℝ) (ht : t ∈ Icc a cut) := hobs t ⟨ht.1, ht.2.trans hcb⟩
  obtain ⟨hWeightInt, hWeight⟩ := weighted_tail_near_area_le ha hac he μ ν hNearObs
  have hNearInt := intervalIntegrable_abs_tail μ ν hac
  have hFarInt := intervalIntegrable_abs_tail μ ν hcb
  have hFar := partition_tail_area_le ha hac μ ν N endpoint hmono hfirst hlast hμ hν
    (fun t ht => hobs t ⟨hac.trans ht.1, ht.2⟩)
  have hb : 0 ≤ b := ha.le.trans (hac.trans hcb)
  have hNear : (∫ t in Icc a cut, |tail μ t - tail ν t|) ≤
      (cut - a) * ε + b * Real.sqrt ((cut - a) * (ε * (4 * a⁻¹))) := by
    calc
      _ ≤ ∫ t in Icc a cut, ε + b * |weightedTail μ t - weightedTail ν t| := by
        refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mp hNearInt)
          ((by simp : IntegrableOn (fun _ : ℝ => ε) (Icc a cut) volume).add
            (show IntegrableOn (fun t => b * |weightedTail μ t - weightedTail ν t|) (Icc a cut) volume
              from hWeightInt.const_mul b)) measurableSet_Icc ?_
        intro t ht
        rw [tail_decomposition ha μ t, tail_decomposition ha ν t]
        rw [show survival μ t + t * weightedTail μ t - (survival ν t + t * weightedTail ν t)
          = (survival μ t - survival ν t) + t * (weightedTail μ t - weightedTail ν t) by ring]
        refine (abs_add_le ..).trans (add_le_add (hNearObs t ht) ?_)
        rw [abs_mul, abs_of_nonneg (ha.le.trans ht.1)]
        exact mul_le_mul_of_nonneg_right (ht.2.trans hcb) (abs_nonneg _)
      _ = (cut - a) * ε + b * ∫ t in Icc a cut, |weightedTail μ t - weightedTail ν t| := by
        rw [integral_add (by simp) (hWeightInt.const_mul b),
          integral_const_mul]
        simp [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hac)]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hWeight hb) _
  have hSplit :
      (∫ t in Icc a b, |tail μ t - tail ν t|) =
        (∫ t in Icc a cut, |tail μ t - tail ν t|) + ∫ t in Icc cut b, |tail μ t - tail ν t| := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hac.trans hcb),
      ← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le hcb,
      intervalIntegral.integral_add_adjacent_intervals hNearInt hFarInt]
  rw [hSplit]
  linarith only [hNear, hFar]

end D5.S3.Analytic.Interpolation.SectorTimeGapPartition
