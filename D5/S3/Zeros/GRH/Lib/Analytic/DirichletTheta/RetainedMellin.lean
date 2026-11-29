/- GID: D5/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/RetainedMellin
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/DirichletTheta/RetainedMellin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The retained theta Mellin series and its explicit power tail. -/
import D5.S3.Zeros.GRH.Lib.Analytic.DirichletTheta.MellinTheta

/-! The retained Gaussian theta Mellin series and its finite truncation bound. -/

set_option autoImplicit false

open MeasureTheory Set

private theorem norm_gaussianMonomial_le_rpow (j : Fin 2) {p u : ℝ} (hp : 0 < p)
    (hu : 0 < u) : ‖gaussianMonomial j u‖ ≤ 3 * p ^ p * u ^ (-p) := by
  have hx : 0 < u / p := div_pos hu hp
  have hbase : u / p ≤ Real.exp (u / p) := by
    linarith [Real.add_one_le_exp (u / p)]
  have hexp := Real.rpow_le_rpow_of_nonpos hx hbase (neg_nonpos.mpr hp.le)
  rw [← Real.exp_mul, show u / p * -p = -u by field_simp,
    Real.div_rpow hu.le hp.le, Real.rpow_neg hp.le, div_inv_eq_mul] at hexp
  have hunit : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
  calc
    ‖gaussianMonomial j u‖ ≤ 3 * Real.exp (-u) ^ 2 := norm_gaussianMonomial_le hu.le
    _ ≤ 3 * Real.exp (-u) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit (Real.exp_nonneg _))
        (by norm_num)
    _ ≤ 3 * p ^ p * u ^ (-p) := by
      rw [mul_assoc, mul_comm (p ^ p)]
      gcongr

private theorem integral_scale_gaussianMonomial (j : Fin 2) (s a : ℂ) {b d : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) :
    (∫ t in Ioi d, (t : ℂ) ^ (s - 1) * (a * (gaussianMonomial j (b * t) : ℂ))) =
      a * (b : ℂ) ^ (-s) * (∫ u in Ioi (b * d),
        (u : ℂ) ^ (s - 1) * (gaussianMonomial j u : ℂ)) := by
  let H (u : ℝ) : ℂ := (u : ℂ) ^ (s - 1) * (gaussianMonomial j u : ℂ)
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hscale : (b : ℂ) ^ (-s) * b * (b : ℂ) ^ (s - 1) = 1 := by
    calc
      _ = (b : ℂ) ^ (-s) * (b : ℂ) ^ (1 : ℂ) * (b : ℂ) ^ (s - 1) := by
        rw [Complex.cpow_one]
      _ = (b : ℂ) ^ (-s + 1 + (s - 1)) := by
        rw [Complex.cpow_add _ _ hb0, Complex.cpow_add _ _ hb0]
      _ = 1 := by rw [show -s + 1 + (s - 1) = 0 by ring, Complex.cpow_zero]
  have hpoint : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (a * (gaussianMonomial j (b * t) : ℂ)))
      (fun t ↦ (a * (b : ℂ) ^ (-s)) * (b • H (b * t))) (Ioi d) := by
    intro t ht
    have ht0 : 0 < t := hd.trans_lt ht
    dsimp [H]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le ht0.le]
    calc
      _ = a * (((b : ℂ) ^ (-s) * b * (b : ℂ) ^ (s - 1)) *
          ((t : ℂ) ^ (s - 1) * (gaussianMonomial j (b * t) : ℂ))) := by
        rw [hscale, one_mul]
        ring
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, integral_smul,
    integral_comp_mul_left_Ioi' H d hb]

private theorem retainedMellin_tail_bound {A : ℕ → ℂ} {I : ℂ} {C p : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (hSum : HasSum (fun n : ℕ+ ↦ A n) I)
    (hA : ∀ n : ℕ+, ‖A n‖ ≤ C * (n : ℝ) ^ (-p)) (N : ℕ) (hN : 1 ≤ N) :
    ‖I - ∑ n ∈ Finset.Ioc 0 N, A n‖ ≤ C * (N : ℝ) ^ (1 - p) / (p - 1) := by
  have hNat : HasSum (fun n : ℕ ↦ A (n + 1)) I := hasSum_pnat_iff_hasSum_succ.mp hSum
  have hHead : ∑ n ∈ Finset.Ioc 0 N, A n = ∑ n ∈ Finset.range N, A (n + 1) := by
    rw [← Finset.Ico_succ_succ_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hSplit : (∑ n ∈ Finset.range N, A (n + 1)) + (∑' n : ℕ, A (n + N + 1)) = I :=
    (hNat.summable.sum_add_tsum_nat_add N).trans hNat.tsum_eq
  have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (neg_lt_neg hp)
  have hshift : Summable (fun n : ℕ ↦ C * ((n + N + 1 : ℕ) : ℝ) ^ (-p)) := by
    simpa only [Nat.add_assoc] using
      ((summable_nat_add_iff (N + 1)).mpr hpow).mul_left C
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Ici (N : ℝ)) :=
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx) hxy
      (neg_nonpos.mpr (zero_le_one.trans hp.le))
  have htest := hanti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) hNpos)
    (fun x hx ↦ Real.rpow_nonneg (hNpos.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (neg_lt_neg hp) hNpos,
    show -p + 1 = -(p - 1) by ring, neg_div_neg_eq,
    show -(p - 1) = 1 - p by ring] at htest
  have hrem : I - ∑ n ∈ Finset.Ioc 0 N, A n = ∑' n : ℕ, A (n + N + 1) := by
    rw [hHead, ← hSplit, add_sub_cancel_left]
  rw [hrem]
  calc
    ‖∑' n : ℕ, A (n + N + 1)‖ ≤ ∑' n : ℕ, C * ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
      refine tsum_of_norm_bounded hshift.hasSum fun n ↦ ?_
      exact hA ⟨n + N + 1, Nat.succ_pos _⟩
    _ ≤ C * (N : ℝ) ^ (1 - p) / (p - 1) := by
      rw [tsum_mul_left, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htest hC

/-- The theta Mellin integral over `t > T⁻¹` is the sum of the scaled Gaussian integrals
over `u > n / T`. The same coefficients give an explicit power bound after truncation at `N`. -/
theorem hasSum_retained_mellin_gaussianTheta_and_tail_bound (j : Fin 2) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (s : ℂ) {T p : ℝ} (hT : 0 < T) (hp : 1 < p) (hsp : s.re < p) :
    let A (n : ℕ) : ℂ := c n * (n : ℂ) ^ (-s) * (∫ u in Ioi ((n : ℝ) / T),
      (u : ℂ) ^ (s - 1) * (gaussianMonomial j u : ℂ))
    let I : ℂ := ∫ t in Ioi T⁻¹, (t : ℂ) ^ (s - 1) • gaussianTheta j c t
    HasSum (fun n : ℕ+ ↦ A n) I ∧
      ∀ N : ℕ, 1 ≤ N → ‖I - ∑ n ∈ Finset.Ioc 0 N, A n‖ ≤
        3 * p ^ p * T ^ (p - s.re) * (N : ℝ) ^ (1 - p) / ((p - s.re) * (p - 1)) := by
  intro A I
  let F (n : ℕ+) (t : ℝ) : ℂ :=
    (t : ℂ) ^ (s - 1) * (c n * (gaussianMonomial j ((n : ℝ) * t) : ℂ))
  let e := s.re - p - 1
  let C := 3 * p ^ p * T ^ (p - s.re) / (p - s.re)
  have hd : 0 < T⁻¹ := inv_pos.mpr hT
  have hp0 : 0 < p := zero_lt_one.trans hp
  have he : e < -1 := by dsimp [e]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor (n : ℕ+) (t : ℝ) (ht : t ∈ Ioi T⁻¹) :
      ‖F n t‖ ≤ (3 * p ^ p * (n : ℝ) ^ (-p)) * t ^ e := by
    have ht0 : 0 < t := hd.trans ht
    have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hg := norm_gaussianMonomial_le_rpow j hp0 (mul_pos hn ht0)
    calc
      ‖F n t‖ = t ^ (s.re - 1) * (‖c n‖ * ‖gaussianMonomial j ((n : ℝ) * t)‖) := by
        simp [F, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      _ ≤ t ^ (s.re - 1) * (1 * (3 * p ^ p * ((n : ℝ) * t) ^ (-p))) := by
        gcongr
        exact hc n
      _ = _ := by
        rw [one_mul, Real.mul_rpow hn.le ht0.le]
        have hpow : t ^ (s.re - 1) * t ^ (-p) = t ^ e := by
          rw [← Real.rpow_add ht0, show s.re - 1 + -p = e by dsimp [e]; ring]
        rw [← hpow]
        ring
  have hIntMajor (n : ℕ+) :
      IntegrableOn (fun t : ℝ ↦ (3 * p ^ p * (n : ℝ) ^ (-p)) * t ^ e) (Ioi T⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt he hd).const_mul _
  have hFInt (n : ℕ+) : IntegrableOn (F n) (Ioi T⁻¹) := by
    refine (hIntMajor n).mono' (?_ : AEStronglyMeasurable (F n)
      (volume.restrict (Ioi T⁻¹))) (ae_restrict_of_forall_mem measurableSet_Ioi (hmajor n))
    have hcont : ContinuousOn (F n) (Ioi T⁻¹) := by
      intro t ht
      have ht0 : 0 < t := hd.trans ht
      have hpow := Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0.ne')
      apply hpow.continuousWithinAt.mul
      dsimp [gaussianMonomial]
      fun_prop
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hIntegralPower : (∫ t in Ioi T⁻¹, t ^ e) = T ^ (p - s.re) / (p - s.re) := by
    rw [integral_Ioi_rpow_of_lt he hd, show e + 1 = -(p - s.re) by dsimp [e]; ring,
      Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv, neg_div_neg_eq]
  have hNorm (n : ℕ+) : (∫ t in Ioi T⁻¹, ‖F n t‖) ≤ C * (n : ℝ) ^ (-p) := by
    calc
      _ ≤ ∫ t in Ioi T⁻¹, (3 * p ^ p * (n : ℝ) ^ (-p)) * t ^ e :=
        setIntegral_mono_of_nonneg (fun t _ ↦ norm_nonneg (F n t)) (hmajor n) (hIntMajor n)
      _ = _ := by rw [integral_const_mul, hIntegralPower]; dsimp [C]; ring
  have hSummable : Summable (fun n : ℕ+ ↦ ∫ t in Ioi T⁻¹, ‖F n t‖) := by
    have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) :=
      Real.summable_nat_rpow.mpr (neg_lt_neg hp)
    exact ((summable_pnat_iff_summable_nat.mpr hpow).mul_left C).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun t ↦ norm_nonneg (F n t)) hNorm
  have hIntTsum : (∫ t in Ioi T⁻¹, ∑' n : ℕ+, F n t) = I := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [F, gaussianTheta, smul_eq_mul, tsum_mul_left]
  have hScale (n : ℕ+) : (∫ t in Ioi T⁻¹, F n t) = A n := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
    simpa only [F, A, Complex.ofReal_natCast, div_eq_mul_inv] using
      integral_scale_gaussianMonomial j s (c n) hn hd.le
  have hSum : HasSum (fun n : ℕ+ ↦ A n) I := by
    rw [← hIntTsum]
    exact (hasSum_integral_of_summable_integral_norm hFInt hSummable).congr_fun
      (fun n ↦ (hScale n).symm)
  refine ⟨hSum, fun N hN ↦ ?_⟩
  have hA (n : ℕ+) : ‖A n‖ ≤ C * (n : ℝ) ^ (-p) := by
    rw [← hScale]
    exact (norm_integral_le_integral_norm _).trans (hNorm n)
  convert retainedMellin_tail_bound hp hC hSum hA N hN using 1
  dsimp [C]
  rw [div_mul_eq_mul_div, div_div]
