/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/CompleteDecadeMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact centered mass and logarithmic moment on the complete decimal decades. -/
import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitGeometry

open Set Finset MeasureTheory intervalIntegral Real
open scoped Topology

namespace Hyman

noncomputable section

/-- The centered logarithmic moment per unit of length in the complete decades. -/
def centeredLogCoefficient (d : ℕ) : ℝ :=
  (((d : ℝ) + 1) * log ((d : ℝ) + 1) - (d : ℝ) * log d - (10 / 9) * log 10) / 9

private theorem digit_in_decade {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℤ) :
    digitSet d ∩ Ico ((10 : ℝ)^k) ((10 : ℝ)^(k + 1)) = cell d k := by
  apply Set.Subset.antisymm
  · rintro t ⟨ht, hk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    have hj' := cell_subset_decade hd hd' j hj
    have he : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · exact False.elim ((not_lt_of_ge (show (10 : ℝ)^(j + 1) ≤ t from
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega : j + 1 ≤ k)).trans
            hk.1)) hj'.2)
      · exact h
      · exact False.elim ((not_lt_of_ge (show (10 : ℝ)^(k + 1) ≤ t from
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega : k + 1 ≤ j)).trans
            hj'.1)) hk.2)
    simpa only [he] using hj
  · intro t ht
    exact ⟨mem_iUnion.mpr ⟨k, ht⟩, cell_subset_decade hd hd' k ht⟩

private theorem weighted_integrable {d : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => weight d t * f t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  refine hf.norm.mono' ((weight_measurable d).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs (weight d t), abs_of_nonneg (weight_nonneg d t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one d t)

private theorem integral_weight_decade {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℕ)
    (f : ℝ → ℝ) :
    (∫ t in (10 : ℝ)^k..(10 : ℝ)^(k+1), weight d t * f t) =
      ∫ t in (d : ℝ) * 10^k..((d : ℝ) + 1) * 10^k, f t := by
  have hlo : (10 : ℝ)^k ≤ (10 : ℝ)^(k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hhi : (d : ℝ) * 10^k ≤ ((d : ℝ) + 1) * 10^k :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hi : (fun t => weight d t * f t) = (digitSet d).indicator f := by
    ext t
    by_cases ht : t ∈ digitSet d <;> simp [weight, ht]
  have he := digit_in_decade hd hd' (k : ℤ)
  rw [zpow_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast] at he
  rw [hi, integral_of_le hlo, ← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator (digitSet_measurable d), inter_comm, he, cell, zpow_natCast,
    integral_of_le hhi, integral_Ico_eq_integral_Ioc]

/-- Integrating a digit weight over a complete prefix sums its integrals over the digit cells. -/
private theorem integral_weight_complete_decades {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9)
    (k : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 ((10 : ℝ)^k)) :
    (∫ t in (1 : ℝ)..(10 : ℝ)^k, weight d t * f t) =
      ∑ j ∈ Finset.range k, ∫ t in (d : ℝ) * 10^j..((d : ℝ) + 1) * 10^j, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : 1 ≤ (10 : ℝ)^k := one_le_pow₀ (by norm_num)
    have h₂ : (10 : ℝ)^k ≤ (10 : ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm : (10 : ℝ)^k ∈ uIcc (1 : ℝ) (10^(k+1)) :=
      by rw [uIcc_of_le (h₁.trans h₂)]; exact ⟨h₁, h₂⟩
    have hleft := hf.mono_set (uIcc_subset_uIcc_left hm)
    have hright := hf.mono_set (uIcc_subset_uIcc_right hm)
    rw [← integral_add_adjacent_intervals (weighted_integrable h₁ hleft)
      (weighted_integrable h₂ hright), ih hleft, integral_weight_decade hd hd',
      Finset.sum_range_succ]

private theorem centered_mass_interval {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℕ) :
    (∫ t in (1 : ℝ)..(10 : ℝ)^k, weight d t - 1 / 9) = 0 := by
  have hk : 1 ≤ (10 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hi : IntervalIntegrable (weight d) volume 1 ((10 : ℝ)^k) := by
    simpa only [mul_one] using
      weighted_integrable (d := d) hk (f := fun _ => 1) intervalIntegrable_const
  rw [integral_sub hi intervalIntegrable_const]
  have hw := integral_weight_complete_decades hd hd' k
    (f := fun _ => (1 : ℝ)) intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hw
  rw [hw]
  have hs (j : ℕ) : ((d : ℝ) + 1) * (10 : ℝ)^j - (d : ℝ) * 10^j = 10^j := by ring
  simp_rw [hs]
  rw [geom_sum_eq (by norm_num : (10 : ℝ) ≠ 1)]
  simp [smul_eq_mul]
  ring

private theorem centered_log_decade {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (k : ℕ) :
    (∫ t in (10 : ℝ)^k..(10 : ℝ)^(k+1), (weight d t - 1 / 9) * log t) =
      9 * centeredLogCoefficient d * 10^k := by
  have hD : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hy : 0 < (10 : ℝ)^k := by positivity
  have hle : (10 : ℝ)^k ≤ (10 : ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [sub_mul]
  rw [integral_sub (weighted_integrable hle intervalIntegrable_log')
    (intervalIntegrable_log'.const_mul _), intervalIntegral.integral_const_mul,
    integral_weight_decade hd hd', integral_log, integral_log, pow_succ',
    Real.log_mul (by positivity : (↑d + 1 : ℝ) ≠ 0) hy.ne',
    Real.log_mul hD.ne' hy.ne', Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) hy.ne']
  unfold centeredLogCoefficient
  ring

/-- The strict geometric prefix has zero centered mass and an exact logarithmic moment. -/
theorem centered_complete_decade_log_moment :
    let count := fun p : ℕ × ℝ => weight p.1 p.2
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 → ∀ k : ℕ,
    (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), count (d, t) - 1 / 9) = 0 ∧
    (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), (count (d, t) - 1 / 9) * log t) =
      ((10 : ℝ)^k - 1) * centeredLogCoefficient d := by
  intro _count d hd hd' k
  change
    (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), weight d t - 1 / 9) = 0 ∧
    (∫ t in Ico (1 : ℝ) ((10 : ℝ)^k), (weight d t - 1 / 9) * log t) =
      ((10 : ℝ)^k - 1) * centeredLogCoefficient d
  have hk : 1 ≤ (10 : ℝ)^k := one_le_pow₀ (by norm_num)
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc, ← integral_of_le hk,
    ← integral_of_le hk]
  refine ⟨centered_mass_interval hd hd' k, ?_⟩
  have hi {a b : ℝ} (hab : a ≤ b) :
      IntervalIntegrable (fun t => (weight d t - 1 / 9) * log t) volume a b := by
    simp only [sub_mul]
    exact (weighted_integrable hab intervalIntegrable_log').sub
      (intervalIntegrable_log'.const_mul _)
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : 1 ≤ (10 : ℝ)^k := one_le_pow₀ (by norm_num)
    have h₂ : (10 : ℝ)^k ≤ (10 : ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← integral_add_adjacent_intervals (hi h₁) (hi h₂),
      ih h₁, centered_log_decade hd hd', pow_succ']
    ring

end
end Hyman
