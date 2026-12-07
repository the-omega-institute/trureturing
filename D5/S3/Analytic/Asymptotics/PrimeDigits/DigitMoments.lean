/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DigitMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Logarithmic moments of decimal digit intervals at an arbitrary significand. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitGeometry

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman

private def previous (d : ℕ) : Set ℝ := ⋃ n : ℕ, cell d (-(n + 1 : ℤ))

private theorem previous_bound {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    previous d ⊆ Ioo (0 : ℝ) 1 := by
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  have h := cell_subset_decade hd hd' _ hn
  exact ⟨(zpow_pos (by norm_num) _).trans_le h.1,
    h.2.trans_le (by
      rw [← zpow_zero (10 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))⟩

private theorem intersections {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {s : ℝ} (hs : s ∈ Ico 1 10) :
    digitSet d ∩ Ico 0 s = previous d ∪ Ico d (clippedEnd d s) := by
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    have h := cell_subset_decade hd hd' _ hj
    by_cases hj₀ : j < 0
    · left
      refine mem_iUnion.mpr ⟨(-j-1).toNat, ?_⟩
      convert hj using 2
      omega
    have hej : j = 0 := by
      by_contra hn
      have h' : (10 : ℝ) ≤ z := h.1.trans' (by
        conv_lhs => rw [← zpow_one (10 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
      linarith [hz'.2, hs.2]
    subst j
    right
    have hh : (d : ℝ) ≤ z ∧ z < (d : ℝ) + 1 := by simpa [cell] using hj
    exact ⟨hh.1, (lt_min hh.2 hz'.2).trans_le (le_max_right _ _)⟩
  · rintro (hz | hz)
    · have h := previous_bound hd hd' hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact ⟨mem_iUnion.mpr ⟨_, hn⟩, ⟨h.1.le, h.2.trans_le hs.1⟩⟩
    · have h : z < min (d + 1 : ℝ) s := by
        have hh : z < max (d : ℝ) (min (d + 1 : ℝ) s) := hz.2
        exact (lt_max_iff.mp hh).resolve_left (not_lt_of_ge hz.1)
      exact ⟨mem_iUnion.mpr ⟨0, by simpa [cell] using And.intro hz.1 (lt_min_iff.mp h).1⟩,
        ⟨(Nat.cast_nonneg d).trans hz.1, (lt_min_iff.mp h).2⟩⟩

private theorem interval_previous {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (∫ _ in cell d (-(n + 1 : ℤ)), (1 : ℝ)) = (1 / 10 : ℝ)^(n + 1) ∧
    (∫ x in cell d (-(n + 1 : ℤ)), log x) =
      (1 / 10 : ℝ)^(n + 1) * (A d - 1 - (n + 1 : ℝ) * log 10) := by
  have hp : 0 < (10 : ℝ)^(-(n + 1 : ℤ)) := zpow_pos (by norm_num) _
  have he : (10 : ℝ)^(-(n + 1 : ℤ)) = (1 / 10 : ℝ)^(n + 1) := by
    rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, ← inv_pow, one_div]
  have hl : log ((10 : ℝ)^(-(n + 1 : ℤ))) = -(n + 1 : ℝ) * log 10 := by
    rw [Real.log_zpow]
    push_cast
    rfl
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd'pos : (0 : ℝ) < d + 1 := by positivity
  have hab : (d : ℝ) * 10^(-(n + 1 : ℤ)) ≤ (d + 1 : ℝ) * 10^(-(n + 1 : ℤ)) := by gcongr; linarith
  simp only [cell, integral_Ico_eq_integral_Ioc, ← integral_of_le hab]
  constructor
  · rw [intervalIntegral.integral_const, smul_eq_mul, he]
    ring
  · rw [integral_log, Real.log_mul hd'pos.ne' hp.ne', Real.log_mul hdpos.ne' hp.ne', hl, he]
    unfold A
    ring

private theorem previous_moments {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    (∫ _ in previous d, (1 : ℝ)) = 1 / 9 ∧
    (∫ x in previous d, log x) = (A d - 1) / 9 - 10 * log 10 / 81 := by
  have hs (n : ℕ) : MeasurableSet (cell d (-(n + 1 : ℤ))) := measurableSet_Ico
  have hp : Pairwise (fun i j : ℕ ↦ Disjoint (cell d (-(i + 1 : ℤ))) (cell d (-(j + 1 : ℤ)))) := by
    intro i j hij
    exact cell_disjoint hd hd' (by omega : -(i + 1 : ℤ) ≠ -(j + 1 : ℤ))
  have hi : IntegrableOn Real.log (previous d) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 intervalIntegrable_log').mono_set
      (previous_bound hd hd')
  have hi' : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (previous d) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 intervalIntegrable_const).mono_set
      (previous_bound hd hd')
  have hgeom := hasSum_geometric_of_lt_one (r := 1/10) (by norm_num) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/10 : ℝ)) (by norm_num)
  have hs₀ : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ)^(n + 1)) (1/9) := by
    convert hgeom.mul_left (1 / 10 : ℝ) using 1
    · ext n
      rw [pow_succ, mul_comm]
    · norm_num
  have hs₁ : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ)^(n + 1) * (A d - 1 - (n + 1 : ℝ) * log 10))
      ((A d - 1) / 9 - 10 * log 10 / 81) := by
    convert (hs₀.mul_right (A d - 1)).sub
      (((hn.mul_left (1 / 10 : ℝ)).add hs₀).mul_right (log 10)) using 1
    · ext n
      rw [pow_succ]
      ring
    · norm_num
      ring
  constructor
  · have h := hasSum_integral_iUnion hs hp hi'
    simp only [(interval_previous hd _).1] at h
    exact h.unique hs₀
  · have h := hasSum_integral_iUnion hs hp hi
    simp only [(interval_previous hd _).2] at h
    exact h.unique hs₁

private theorem moment_split {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {s : ℝ} (hs : s ∈ Ico 1 10)
    {p : ℝ → ℝ} (hp : IntervalIntegrable p volume 0 s) :
    (∫ x in (0 : ℝ)..s, weight d x * p x) =
      (∫ x in previous d, p x) + ∫ x in (d : ℝ)..clippedEnd d s, p x := by
  have hs₀ : 0 ≤ s := by linarith [hs.1]
  have he : (d : ℝ) ≤ clippedEnd d s := le_max_left _ _
  have hdis : Disjoint (previous d) (Ico d (clippedEnd d s)) := by
    apply Set.disjoint_left.2
    intro x hx hx'
    have hh : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (not_lt_of_ge (hh.trans hx'.1)) (previous_bound hd hd' hx).2
  have hi : IntegrableOn p (digitSet d ∩ Ico 0 s) :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hs₀).1 hp).mono_set inter_subset_right
  rw [intersections hd hd' hs] at hi
  rw [integral_of_le hs₀, ← integral_Ico_eq_integral_Ioc]
  have hmul : (fun x : ℝ ↦ weight d x * p x) = (digitSet d).indicator p := by
    ext x
    by_cases hx : x ∈ digitSet d <;> simp [weight, hx]
  rw [hmul, setIntegral_indicator (digitSet_measurable d), Set.inter_comm, intersections hd hd' hs,
    setIntegral_union hdis measurableSet_Ico (hi.mono_set subset_union_left) (hi.mono_set subset_union_right),
    integral_Ico_eq_integral_Ioc, integral_of_le he]

private theorem raw_moments {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {s : ℝ} (hs : s ∈ Ico 1 10) :
    (∫ x in (0 : ℝ)..s, weight d x) = D d s ∧
    (∫ x in (0 : ℝ)..s, weight d x * log x) = -E d s := by
  have h := previous_moments hd hd'
  have hs₀ : 0 ≤ s := by linarith [hs.1]
  constructor
  · simpa only [mul_one, h.1, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      clippedEnd_eq hs₀, add_sub_cancel_left, D] using
      moment_split hd hd' hs (p := fun _ ↦ 1) intervalIntegrable_const
  · rw [moment_split hd hd' hs intervalIntegrable_log', h.2, partial_log hs₀]
    have hl : log (10 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold E cDigit
    split_ifs <;> field_simp <;> ring

theorem scaled_moments {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) {N : ℝ} (hN : 1 ≤ N) :
    (∫ u in (0 : ℝ)..1, weight d (N * u)) = P d (η N) ∧
    ((∫ u in (0 : ℝ)..1, weight d (N * u) * (-log u)) - P d (η N)) =
      Φ d (η N) * log 10 := by
  let s := η N
  have hs := η_bounds hN
  have hsp : 0 < s := by dsimp [s]; linarith [hs.1]
  have hspos : 0 < D d s := by
    unfold D
    rw [g_eq_clip hsp.le]
    positivity
  have hscale (u : ℝ) : weight d (N * u) = weight d (s * u) := by
    have h := digitSet_scale_iff d (K N : ℤ) (s * u)
    have he : (10 : ℝ)^(K N : ℤ) * (s * u) = N * u := by
      rw [zpow_natCast]
      dsimp [s, η]
      field_simp
    rw [he] at h
    by_cases hu : s * u ∈ digitSet d <;> simp [weight, hu, h]
  have hr := raw_moments hd hd' hs
  have h₁ : (∫ u in (0 : ℝ)..1, weight d (N * u)) = D d s / s := by
    simp_rw [hscale]
    rw [integral_comp_mul_left _ hsp.ne', mul_zero, mul_one, hr.1, smul_eq_mul]
    ring
  refine ⟨h₁.trans (printed_P_eq d s).symm, ?_⟩
  have h₂ : (∫ u in (0 : ℝ)..1, weight d (N * u) * (-log u)) =
      (D d s * log s + E d s) / s := by
    simp_rw [hscale]
    have he : (∫ u in (0 : ℝ)..1, weight d (s * u) * (-log u)) =
        ∫ u in (0 : ℝ)..1, (fun z ↦ weight d z * (log s - log z)) (s * u) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu
      rw [Real.log_mul hsp.ne' hu.1.ne']
      ring
    rw [he, integral_comp_mul_left (fun z ↦ weight d z * (log s - log z)) hsp.ne', mul_zero, mul_one, smul_eq_mul]
    have hi {p : ℝ → ℝ} (hp : Measurable p) (hp' : IntervalIntegrable p volume 0 s) :
        IntervalIntegrable (fun z ↦ weight d z * p z) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsp.le] at hp' ⊢
      exact hp'.norm.mono' ((weight_measurable d).mul hp).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [norm_mul, Real.norm_eq_abs (weight d u), abs_of_nonneg (weight_nonneg d u)]
          exact mul_le_of_le_one_left (norm_nonneg (p u)) (weight_le_one d u))
    simp only [mul_sub]
    rw [integral_sub (hi measurable_const intervalIntegrable_const) (hi Real.measurable_log intervalIntegrable_log'),
      intervalIntegral.integral_mul_const, hr.1, hr.2]
    ring
  change (∫ u in (0 : ℝ)..1, weight d (N * u) * (-log u)) - P d s = Φ d s * log 10
  rw [h₂, Φ, printed_P_eq]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne', hspos.ne']
  ring

end Hyman
