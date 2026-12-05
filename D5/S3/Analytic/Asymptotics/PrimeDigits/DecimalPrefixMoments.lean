/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact logarithmic moments and effective cell estimates for decimal prime prefixes. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DecimalPrefixCounts
import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitMoments

/-! # Exact logarithmic moments and effective cell estimates for decimal prime prefixes -/

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman.DecimalBlock

private def previous (b : DecimalBlock) : Set ℝ :=
  ⋃ n : ℕ, b.scaledCell (-(n + 1 : ℤ))

private theorem previous_subset (b : DecimalBlock) : b.previous ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  have h := b.cell_subset _ hn
  exact ⟨(zpow_pos (by norm_num) _).trans_le h.1, h.2.trans_le (by
    rw [← zpow_zero (10 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))⟩

private theorem intersection (b : DecimalBlock) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    digitSet b.value ∩ Ico 0 s = b.previous ∪ Ico b.α (b.clippedEnd s) := by
  ext x
  constructor
  · rintro ⟨hx, hsx⟩
    obtain ⟨j, hj⟩ := (b.mem_digitSet_iff x).1 hx
    by_cases hneg : j < 0
    · left
      have hidx : -(↑(-j - 1).toNat + 1 : ℤ) = j := by omega
      exact mem_iUnion.mpr ⟨(-j-1).toNat, hidx.symm ▸ hj⟩
    · right
      have hj0 : j = 0 := by
        by_contra hne
        have h : (10 : ℝ) ≤ x := (b.cell_subset j hj).1.trans'
          (by
            simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
              (show 1 ≤ j by omega)))
        exact (hsx.2.trans_le hs.2).not_ge h
      subst j
      exact (b.mem_clippedEnd s x).2 ⟨by simpa [scaledCell] using hj, hsx.2⟩
  · rintro (hx | hx)
    · have h := b.previous_subset hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨(b.mem_digitSet_iff x).2 ⟨_, hn⟩, ⟨h.1.le, h.2.trans_le hs.1⟩⟩
    · obtain ⟨h, hxs⟩ := (b.mem_clippedEnd s x).1 hx
      exact ⟨(b.mem_digitSet_iff x).2 ⟨0, by simpa [scaledCell] using h⟩,
        ⟨(zero_le_one.trans b.bounds.1).trans h.1, hxs⟩⟩

def logJump (b : DecimalBlock) : ℝ := b.β * log b.β - b.α * log b.α

private theorem previous_cell_moments (b : DecimalBlock) (n : ℕ) :
    (∫ _ in b.scaledCell (-(n + 1 : ℤ)), (1 : ℝ)) = (1 / 10 : ℝ)^(n + 1) * b.δ ∧
    (∫ x in b.scaledCell (-(n + 1 : ℤ)), log x) =
      (1 / 10 : ℝ)^(n + 1) * (b.logJump - b.δ - (n + 1 : ℝ) * b.δ * log 10) := by
  have hp : 0 < (10 : ℝ)^(-(n + 1 : ℤ)) := by positivity
  have he : (10 : ℝ)^(-(n + 1 : ℤ)) = (1 / 10 : ℝ)^(n + 1) := by
    rw [zpow_neg, ← Int.natCast_succ, zpow_natCast, ← inv_pow, one_div]
  have hl : log ((10 : ℝ)^(-(n + 1 : ℤ))) = -(n + 1 : ℝ) * log 10 := by
    rw [Real.log_zpow]
    push_cast
    rfl
  have ha : 0 < b.α := zero_lt_one.trans_le b.bounds.1
  have hab := mul_le_mul_of_nonneg_right b.bounds.2.1.le hp.le
  simp only [scaledCell, integral_Ico_eq_integral_Ioc, ← integral_of_le hab]
  constructor
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, he, ← sub_mul, b.width, mul_comm]
  · rw [integral_log, Real.log_mul (ha.trans b.bounds.2.1).ne' hp.ne',
      Real.log_mul ha.ne' hp.ne', hl, he, logJump, ← b.width]
    ring

private theorem previous_moments (b : DecimalBlock) :
    (∫ _ in b.previous, (1 : ℝ)) = b.δ / 9 ∧
    (∫ x in b.previous, log x) = (b.logJump - b.δ) / 9 - 10 * b.δ * log 10 / 81 := by
  have hs (n : ℕ) : MeasurableSet (b.scaledCell (-(n + 1 : ℤ))) := measurableSet_Ico
  have hp : Pairwise (fun i j : ℕ ↦ Disjoint
      (b.scaledCell (-(i + 1 : ℤ))) (b.scaledCell (-(j + 1 : ℤ)))) := by
    intro i j hij
    exact b.cell_disjoint (by omega : -(i + 1 : ℤ) ≠ -(j + 1 : ℤ))
  have hi : IntegrableOn Real.log b.previous :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 intervalIntegrable_log').mono_set
      b.previous_subset
  have hi' : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) b.previous :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 intervalIntegrable_const).mono_set
      b.previous_subset
  have hgeom := hasSum_geometric_of_lt_one (r := 1/10) (by norm_num) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/10 : ℝ)) (by norm_num)
  have hs₀ : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ)^(n + 1)) (1/9) := by
    convert hgeom.mul_left (1 / 10 : ℝ) using 1
    · ext n
      rw [pow_succ, mul_comm]
    · norm_num
  have hs₁ : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ)^(n + 1) *
      (b.logJump - b.δ - (n + 1 : ℝ) * b.δ * log 10))
      ((b.logJump - b.δ) / 9 - 10 * b.δ * log 10 / 81) := by
    convert (hs₀.mul_right (b.logJump - b.δ)).sub
      (((hn.mul_left (1 / 10 : ℝ)).add hs₀).mul_right (b.δ * log 10)) using 1
    · ext n
      rw [pow_succ]
      ring
    · norm_num
      ring
  constructor
  · have h := hasSum_integral_iUnion hs hp hi'
    simp only [(b.previous_cell_moments _).1] at h
    calc
      _ = (1 / 9 : ℝ) * b.δ := h.unique (hs₀.mul_right b.δ)
      _ = _ := by ring
  · have h := hasSum_integral_iUnion hs hp hi
    simp only [(b.previous_cell_moments _).2] at h
    exact h.unique hs₁

private theorem moment_split (b : DecimalBlock) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 s) :
    (∫ x in (0 : ℝ)..s, weight b.value x * f x) =
      (∫ x in b.previous, f x) + ∫ x in b.α..b.clippedEnd s, f x := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.1
  have he : b.α ≤ b.clippedEnd s := le_max_left _ _
  have hdis : Disjoint b.previous (Ico b.α (b.clippedEnd s)) := by
    exact Set.disjoint_left.2 fun x hx hx' ↦ (b.previous_subset hx).2.not_ge (b.bounds.1.trans hx'.1)
  have hi : IntegrableOn f (digitSet b.value ∩ Ico 0 s) :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hs₀).1 hf).mono_set inter_subset_right
  rw [b.intersection hs] at hi
  rw [integral_of_le hs₀, ← integral_Ico_eq_integral_Ioc]
  have hmul : (fun x : ℝ ↦ weight b.value x * f x) = (digitSet b.value).indicator f := by
    ext x
    by_cases hx : x ∈ digitSet b.value <;> simp [weight, hx]
  rw [hmul, setIntegral_indicator (digitSet_measurable _), Set.inter_comm, b.intersection hs,
    setIntegral_union hdis measurableSet_Ico (hi.mono_set subset_union_left) (hi.mono_set subset_union_right),
    integral_Ico_eq_integral_Ioc, integral_of_le he]

def mass (b : DecimalBlock) (s : ℝ) : ℝ := (b.δ / 9 + b.clippedEnd s - b.α) / s

def centeredMoment (b : DecimalBlock) (s : ℝ) : ℝ :=
  (b.δ / 9 * (log s + (10 / 9) * log 10) - b.logJump / 9 +
    b.clippedEnd s * log (s / b.clippedEnd s) - b.α * log (s / b.α)) / s

/-- The second moment here is centered by subtracting the mass. -/
theorem moments (b : DecimalBlock) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    (∫ v in (0 : ℝ)..1, weight b.value (s * v)) = b.mass s ∧
    ((∫ v in (0 : ℝ)..1, weight b.value (s * v) * (-log v)) - b.mass s) =
      b.centeredMoment s := by
  have hsp : 0 < s := zero_lt_one.trans_le hs.1
  have ha : 0 < b.α := zero_lt_one.trans_le b.bounds.1
  have hu : 0 < b.clippedEnd s := ha.trans_le (le_max_left _ _)
  have hm := b.previous_moments
  have hmass : (∫ x in (0 : ℝ)..s, weight b.value x) =
      b.δ / 9 + b.clippedEnd s - b.α := by
    have h := b.moment_split hs (f := fun _ ↦ 1) intervalIntegrable_const
    simp only [mul_one, hm.1, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hlog := b.moment_split hs (f := log) intervalIntegrable_log'
  rw [hm.2, integral_log] at hlog
  constructor
  · rw [integral_comp_mul_left _ hsp.ne', mul_zero, mul_one, hmass, smul_eq_mul, mass]
    ring
  · have he : (∫ v in (0 : ℝ)..1, weight b.value (s * v) * (-log v)) =
        ∫ v in (0 : ℝ)..1, (fun x ↦ weight b.value x * (log s - log x)) (s * v) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with v hv
      rw [uIoc_of_le zero_le_one] at hv
      rw [Real.log_mul hsp.ne' hv.1.ne']
      ring
    rw [he, integral_comp_mul_left (fun x ↦ weight b.value x * (log s - log x)) hsp.ne',
      mul_zero, mul_one, smul_eq_mul]
    have hi {f : ℝ → ℝ} (hf : Measurable f) (hf' : IntervalIntegrable f volume 0 s) :
        IntervalIntegrable (fun x ↦ weight b.value x * f x) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsp.le] at hf' ⊢
      exact hf'.norm.mono' ((weight_measurable _).mul hf).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [norm_mul, Real.norm_eq_abs (weight b.value u), abs_of_nonneg (weight_nonneg _ u)]
          exact mul_le_of_le_one_left (norm_nonneg (f u)) (weight_le_one _ u))
    simp only [mul_sub]
    rw [integral_sub (hi measurable_const intervalIntegrable_const) (hi Real.measurable_log intervalIntegrable_log'),
      intervalIntegral.integral_mul_const, hmass, hlog, mass, centeredMoment,
      Real.log_div hsp.ne' hu.ne', Real.log_div hsp.ne' ha.ne']
    ring

theorem cutoff_moments (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    (∫ v in (0 : ℝ)..1, weight b.value (N * v)) = b.mass (η N) ∧
    ((∫ v in (0 : ℝ)..1, weight b.value (N * v) * (-log v)) - b.mass (η N)) =
      b.centeredMoment (η N) := by
  have hscale (v : ℝ) : weight b.value (N * v) = weight b.value (η N * v) := by
    have h := digitSet_scale_iff b.value (K N : ℤ) (η N * v)
    have he : (10 : ℝ)^(K N : ℤ) * (η N * v) = N * v := by
      rw [zpow_natCast]
      unfold η
      field_simp
    rw [he] at h
    by_cases hv : η N * v ∈ digitSet b.value <;> simp [weight, hv, h]
  have hη := η_bounds hN
  simp_rw [hscale]
  exact b.moments ⟨hη.1, hη.2.le⟩

theorem one_digit_moments (b : DecimalBlock) (hb : b.extra = 0) {s : ℝ} (hs : s ∈ Ico (1 : ℝ) 10) :
    b.mass s = P b.value s ∧ b.centeredMoment s = Φ b.value s * log 10 := by
  have hK : K s = 0 := by
    by_contra hk
    have hpow : (10 : ℝ)^1 ≤ 10 ^ K s :=
      pow_le_pow_right₀ (by norm_num) (Nat.pos_of_ne_zero hk)
    exact hs.2.not_ge (by simpa using hpow.trans (pow_K_bounds hs.1).1)
  have hη : η s = s := by simp [η, hK]
  have hd : 1 ≤ b.value := by simpa [hb] using b.lower
  have hd' : b.value ≤ 9 := by have h := b.upper; rw [hb] at h; norm_num at h; omega
  have hp := Hyman.scaled_moments hd hd' hs.1
  rw [hη] at hp
  have hm := b.moments ⟨hs.1, hs.2.le⟩
  refine ⟨hm.1.symm.trans hp.1, hm.2.symm.trans ?_⟩
  rw [← hm.1, hp.1]
  exact hp.2

end Hyman.DecimalBlock

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman.DecimalBlock

-- The truncated kernel argument follows the private one-digit proof in DigitCounts.
private def kernel (t : ℝ) : ℝ := if 2 ≤ t then 1 / log t else 0

private theorem kernelIntegrable {b : ℝ} (_hb : 1 ≤ b) :
    IntegrableOn kernel (Ico 1 b) := by
  have hbnd : ∀ x : ℝ, ‖kernel x‖ ≤ 2 := by
    intro x
    unfold kernel
    split_ifs with h
    · have hl := log_two_half.trans_le (Real.log_le_log (by norm_num) h)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    · simp
  have hm : Measurable kernel := by
    unfold kernel
    exact Measurable.ite measurableSet_Ici (measurable_const.div Real.measurable_log) measurable_const
  exact (integrableOn_const (C := (2 : ℝ)) (measure_Ico_lt_top.ne)).norm.mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x ↦ by simpa using hbnd x))

private theorem kernel_primitive {b : ℝ} (_hb : 1 ≤ b) :
    (∫ x in Ico 1 b, kernel x) = li b := by
  by_cases h : 2 ≤ b
  · rw [li, ite_eq_left h, integral_of_le h]
    have he : kernel = (Ici 2).indicator (fun x ↦ 1 / log x) := rfl
    rw [he, setIntegral_indicator measurableSet_Ici]
    have hi : Ico (1 : ℝ) b ∩ Ici 2 = Ico 2 b := by ext x; simp
    rw [hi, integral_Ico_eq_integral_Ioc]
  · rw [li, ite_eq_right h]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
      simp [kernel, not_le_of_gt (hx.2.trans_le (le_of_not_ge h))])

private theorem kernel_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x in Ico a b, kernel x) = li b - li a := by
  have hb := ha.trans hab
  rw [← kernel_primitive hb, ← kernel_primitive ha]
  have hdis : Disjoint (Ico 1 a) (Ico a b) := by
    exact Set.disjoint_left.2 (fun _ hx hy ↦ (not_lt_of_ge hy.1) hx.2)
  have he : Ico (1 : ℝ) a ∪ Ico a b = Ico 1 b := Ico_union_Ico_eq_Ico ha hab
  have hi := kernelIntegrable hb
  have h := setIntegral_union (f := kernel) hdis measurableSet_Ico
    (hi.mono_set (Ico_subset_Ico_right hab)) (hi.mono_set (Ico_subset_Ico_left ha))
  rw [he] at h
  linarith


/-- The kernel is cut off at 2, including for a cell that straddles 2. -/
theorem integral_eq_sum (b : DecimalBlock) {N : ℝ} (hN : 2 ≤ N) :
    (∫ t in (2 : ℝ)..N, weight b.value t / log t) =
      ∑ j ∈ Finset.range (K N + 1), (li (b.high j N) - li (b.low j)) := by
  have hn : 1 ≤ N := by linarith
  have hlo (j : ℕ) : 1 ≤ b.low j :=
    one_le_mul_of_one_le_of_one_le b.bounds.1 (one_le_pow₀ (by norm_num))
  rw [integral_of_le hN, ← integral_Ico_eq_integral_Ioc]
  have he : (fun t : ℝ ↦ weight b.value t / log t) =
      (digitSet b.value).indicator (fun t ↦ 1 / log t) := by
    ext t
    by_cases ht : t ∈ digitSet b.value <;> simp [weight, ht]
  rw [he, setIntegral_indicator (digitSet_measurable _)]
  have hh : (∫ t in Ico (2 : ℝ) N ∩ digitSet b.value, 1 / log t) =
      ∫ t in digitSet b.value ∩ Ico 1 N, kernel t := by
    rw [show kernel = (Ici 2).indicator (fun x ↦ 1 / log x) from rfl,
      setIntegral_indicator measurableSet_Ici]
    have hset : Ico (2 : ℝ) N ∩ digitSet b.value = (digitSet b.value ∩ Ico 1 N) ∩ Ici 2 := by
      ext x : 1
      simp only [mem_inter_iff, mem_Ico, mem_Ici]
      constructor
      · rintro ⟨⟨h₂, h₃⟩, h₁⟩
        exact ⟨⟨h₁, by linarith, h₃⟩, h₂⟩
      · rintro ⟨⟨h₁, _, h₃⟩, h₂⟩
        exact ⟨⟨h₂, h₃⟩, h₁⟩
    rw [hset]
  rw [hh, b.clipped_decomposition hn, integral_biUnion_finset]
  · exact Finset.sum_congr rfl (fun j _ ↦ kernel_diff (hlo j) (le_max_left _ _))
  · exact fun _ _ ↦ measurableSet_Ico
  · intro i _ j _ hij
    have sub (l : ℕ) : Ico (b.low l) (b.high l N) ⊆ b.scaledCell (l : ℤ) := by
      intro x hx
      exact ((b.mem_clipped l x N).1 hx).1
    exact (b.cell_disjoint (by exact_mod_cast hij : (i : ℤ) ≠ j)).mono (sub i) (sub j)
  · intro j _
    by_cases hp : b.low j ≤ N
    · exact (kernelIntegrable hn).mono_set (Ico_subset_Ico (hlo j)
        (max_le hp (min_le_right _ _)))
    · have h : b.high j N = b.low j := max_eq_left ((min_le_right _ _).trans (le_of_not_ge hp))
      simp [h]

/-- Both strict endpoints of a nonempty cell are estimated separately. -/
private theorem cell_error (psi : PsiEstimate) {a b M N : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hM : b ≤ M) (hN : b ≤ N) :
    |(primesLT b - primesLT a) - (li b - li a)| ≤ 24002 + 8 * log N * √M := by
  have h (x : ℝ) (hx : 1 ≤ x) (hxM : x ≤ M) (hxN : x ≤ N) :
      4 * √x * log x ≤ 4 * log N * √M := by
    calc
      _ ≤ 4 * √M * log N := by
        have hl := Real.log_nonneg hx
        have hlog := Real.log_le_log (by linarith) hxN
        gcongr
      _ = _ := by ring
  have h₁ := (primeApprox psi ha).trans (add_le_add_right (h a ha (hab.trans hM) (hab.trans hN)) _)
  have h₂ := (primeApprox psi (ha.trans hab)).trans
    (add_le_add_right (h b (ha.trans hab) hM hN) _)
  rw [show (primesLT b - primesLT a) - (li b - li a) =
    (primesLT b - li b) - (primesLT a - li a) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

private theorem sqrt_powers (k : ℕ) :
    (∑ j ∈ Finset.range k, √((10 : ℝ)^(j+1))) ≤ (3 / 2) * √((10 : ℝ)^k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h₃ : (3 : ℝ) ≤ √10 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
    have h : 3 * √((10 : ℝ)^k) ≤ √((10 : ℝ)^(k+1)) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
      exact mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)
    rw [Finset.sum_range_succ]
    linarith

/-- Uniform prime-count error against the finite sum of clipped logarithmic-integral differences. -/
theorem primeCount_approx (b : DecimalBlock) (psi : PsiEstimate) {N : ℝ}
    (hN : 1 ≤ N) :
    |b.primeCount N - ∑ j ∈ Finset.range (K N + 1), (li (b.high j N) - li (b.low j))| ≤
      20 * log N * √N + 24002 * ((K N : ℝ) + 1) + 1 := by
  let err := fun j : ℕ ↦ (primesLT (b.high j N) - primesLT (b.low j)) -
    (li (b.high j N) - li (b.low j))
  have hw := Real.log_nonneg hN
  have hlo (j : ℕ) : 1 ≤ b.low j :=
    one_le_mul_of_one_le_of_one_le b.bounds.1 (one_le_pow₀ (by norm_num))
  have sum_bound : (∑ j ∈ Finset.range (K N), |err j|) ≤
      24002 * (K N : ℝ) + 12 * log N * √N := by
    have hp (j : ℕ) (hj : j ∈ Finset.range (K N)) :
        |err j| ≤ 24002 + (8 * log N) * √((10 : ℝ)^(j+1)) := by
      have hj' := Finset.mem_range.mp hj
      have hb : b.high j N ≤ (10 : ℝ)^(j+1) := by
        rw [b.high_complete hN hj', pow_succ']
        exact mul_le_mul_of_nonneg_right b.bounds.2.2 (by positivity)
      have hc := hb.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hj').trans
        (pow_K_bounds hN).1)
      exact cell_error psi (hlo j) (le_max_left _ _) hb hc
    calc
      _ ≤ ∑ j ∈ Finset.range (K N), (24002 + (8 * log N) * √((10 : ℝ)^(j+1))) :=
        Finset.sum_le_sum hp
      _ = 24002 * (K N : ℝ) + (8 * log N) * ∑ j ∈ Finset.range (K N), √((10 : ℝ)^(j+1)) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (24002 : ℝ)]
      _ ≤ _ := by
        have h := (sqrt_powers (K N)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_K_bounds hN).1) (by norm_num))
        have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * log N by positivity)
        linarith
  have last_bound : |err (K N)| ≤ 24002 + 8 * log N * √N := by
    by_cases hz : b.low (K N) ≤ N
    · have hh : b.high (K N) N ≤ N := max_le hz (min_le_right _ _)
      exact cell_error psi (hlo _) (le_max_left _ _) hh hh
    · have he : b.high (K N) N = b.low (K N) :=
        max_eq_left ((min_le_right _ _).trans (le_of_not_ge hz))
      simp only [err, he, sub_self, abs_zero]
      positivity
  have he : b.primeCount N - ∑ j ∈ Finset.range (K N + 1), (li (b.high j N) - li (b.low j)) =
      (b.primeCount N - ∑ j ∈ Finset.range (K N + 1), (primesLT (b.high j N) - primesLT (b.low j))) +
        ∑ j ∈ Finset.range (K N + 1), err j := by
    simp only [err, Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ 1 + ∑ j ∈ Finset.range (K N + 1), |err j| :=
      (abs_add_le _ _).trans (add_le_add (b.endpoint_error hN) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by
      rw [Finset.sum_range_succ]
      linarith

end Hyman.DecimalBlock

namespace Hyman

open Real Set MeasureTheory intervalIntegral

/-- A measurable unit-bounded weight gives two moments in the unit interval. -/
theorem bounded_weight_moments {w : ℝ → ℝ} (hm : Measurable w) (h₀ : ∀ t, 0 ≤ w t)
    (h₁ : ∀ t, w t ≤ 1) :
    (∫ u in (0 : ℝ)..1, w u) ∈ Icc (0 : ℝ) 1 ∧
    (∫ u in (0 : ℝ)..1, w u * (-log u)) ∈ Icc (0 : ℝ) 1 := by
  have hi {p : ℝ → ℝ} (hp : Measurable p) (hp' : IntervalIntegrable p volume 0 1) :
      IntervalIntegrable (fun u ↦ w u * p u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hp' ⊢
    exact hp'.norm.mono' (hm.mul hp).aestronglyMeasurable (Filter.Eventually.of_forall (fun u ↦ by
      rw [norm_mul, Real.norm_eq_abs (w u), abs_of_nonneg (h₀ u)]
      exact mul_le_of_le_one_left (norm_nonneg (p u)) (h₁ u)))
  have hw : IntervalIntegrable w volume 0 1 := by
    simpa using hi (p := fun _ ↦ 1) measurable_const intervalIntegrable_const
  have hlog (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ -log u :=
    neg_nonneg.2 (Real.log_nonpos hu.1 hu.2)
  refine ⟨⟨integral_nonneg zero_le_one (fun u _ ↦ h₀ u), ?_⟩,
    ⟨integral_nonneg zero_le_one (fun u hu ↦ mul_nonneg (h₀ u) (hlog u hu)), ?_⟩⟩
  · conv_rhs => rw [← show (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 by norm_num]
    exact integral_mono_on zero_le_one hw intervalIntegrable_const (fun u _ ↦ h₁ u)
  · conv_rhs => rw [← show (∫ u in (0 : ℝ)..1, -log u) = 1 by
      rw [intervalIntegral.integral_neg, integral_log_from_zero]; simp]
    exact integral_mono_on zero_le_one
      (hi (p := fun u ↦ -log u) Real.measurable_log.neg intervalIntegrable_log'.neg)
      intervalIntegrable_log'.neg (fun u hu ↦ mul_le_of_le_one_left (hlog u hu) (h₁ u))

end Hyman
