/- GID: D5/S3/Zeros/GRH/New/Curve/FormalParameterPrimeEleven
   generality: I
   mirror-B: D5/B/S3/Zeros/GRH/New/Curve/FormalParameterPrimeEleven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The compact theta coefficient estimate at prime eleven and exponent two. -/

import D5.S3.Zeros.GRH.Lib.CM.LocalHeight.IsogenyIntegrality
import D5.S3.Zeros.GRH.Lib.General.Algebra.JetChainRule

/-! Bounds for the two natural-number factors that arise when integrating the
product of a series with an integral derivative and a sparse integral derivative. -/

set_option autoImplicit false

open PowerSeries Nat Finset IsUltrametricDist

private theorem primeEleven_degree_lt_pow (I : ℕ) (hI : 4 ≤ I) :
    12 + 120 * I < 11 ^ (I / 2 + 1) := by
  induction I using Nat.strong_induction_on with
  | _ I ih =>
    by_cases h : I < 6
    · interval_cases I <;> decide
    · have step := ih (I - 2) (by omega) (by omega)
      have exponent : I / 2 + 1 = ((I - 2) / 2 + 1) + 1 := by omega
      rw [exponent, pow_succ]
      omega

private theorem primeEleven_valuation_lt {n a : ℕ} (hn : 0 < n) (ha : n < 11 ^ a) :
    padicValNat 11 n < a := by
  by_contra! h
  exact (not_lt_of_ge ((pow_le_pow_right₀ (by decide : 1 ≤ (11 : ℕ)) h).trans
    (Nat.le_of_dvd hn pow_padicValNat_dvd))) ha

private theorem primeEleven_valuation_le {n a : ℕ} (h : ¬ 11 ^ (a + 1) ∣ n) :
    padicValNat 11 n ≤ a := by
  by_contra! hv
  exact h ((pow_dvd_pow 11 (by omega : a + 1 ≤ padicValNat 11 n)).trans pow_padicValNat_dvd)

private theorem primeEleven_valuation_sum {I J : ℕ} (hJ : J ≤ I) :
    padicValNat 11 (12 + 120 * I) + padicValNat 11 (11 + 120 * (I - J)) +
        (if I ≤ 1 then 0 else 1) ≤ I + 1 := by
  by_cases hI : 4 ≤ I
  · have hk := primeEleven_degree_lt_pow I hI
    have hi : 11 + 120 * (I - J) < 11 ^ (I / 2 + 1) := by omega
    have a := primeEleven_valuation_lt (by omega : 0 < 12 + 120 * I) hk
    have c := primeEleven_valuation_lt (by omega : 0 < 11 + 120 * (I - J)) hi
    simp only [ite_eq_right (show ¬ I ≤ 1 by omega)]
    omega
  · have h0 := primeEleven_valuation_le (n := 12) (a := 0) (by decide)
    have h1 := primeEleven_valuation_le (n := 132) (a := 1) (by decide)
    have h2 := primeEleven_valuation_le (n := 252) (a := 0) (by decide)
    have h3 := primeEleven_valuation_le (n := 372) (a := 0) (by decide)
    have hsmall (L : ℕ) (hL : L ≤ 1) : padicValNat 11 (11 + 120 * L) ≤ 1 := by
      interval_cases L <;> exact primeEleven_valuation_le (by decide)
    have hnext : padicValNat 11 (11 + 120 * (I - J)) < 3 :=
      primeEleven_valuation_lt (by omega) (by norm_num; omega)
    interval_cases I
    · have hi := hsmall (0 - J) (by omega)
      change padicValNat 11 12 + padicValNat 11 (11 + 120 * (0 - J)) + 0 ≤ 1
      omega
    · have hi := hsmall (1 - J) (by omega)
      change padicValNat 11 132 + padicValNat 11 (11 + 120 * (1 - J)) + 0 ≤ 2
      omega
    · change padicValNat 11 252 + padicValNat 11 (11 + 120 * (2 - J)) + 1 ≤ 3
      omega
    · change padicValNat 11 372 + padicValNat 11 (11 + 120 * (3 - J)) + 1 ≤ 4
      omega

/-- The compact derivative estimate at `p = 11`, `e = 2` and `Q = 120`. The rescaled
congruence part has integral coefficients in degrees 12 and 132, and its remainder is divisible
by `ϖ ^ 120` in the ring of integral power series. -/
theorem norm_coeff_le_of_deriv_prime_eleven [Fact (Nat.Prime 11)]
    {ϖ : ℂ_[11]} (hπ : ‖ϖ ^ 120‖ ^ 2 = (11 : ℝ)⁻¹ ^ 2)
    {m n Z μ : ℂ_[11]⟦X⟧} (hn : d⁄dX n ∈ seriesToCp.range)
    (hw : d⁄dX Z ∈ seriesToCp.range)
    (hZ : ∀ j, ¬ 120 ∣ j → coeff (j + 1) Z = 0)
    (hm : d⁄dX m = n * d⁄dX Z)
    (hμ : μ = (ϖ ^ 12 / 11)⁻¹ • rescale ϖ (congruencePart 120 12 m)) :
    ‖coeff 12 μ‖ ≤ 1 ∧ ‖coeff 132 μ‖ ≤ 1 ∧
      (ϖ ^ 120)⁻¹ • (μ - coeff 12 μ • X ^ 12 - coeff 132 μ • X ^ 132) ∈
        seriesToCp.range := by
  let P := ϖ ^ 120
  let r : ℝ := (11 : ℝ)⁻¹
  have hr : 0 < r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have hP : ‖P‖ = r := by
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg P) hr.le).mp hπ.le
    · exact (sq_le_sq₀ hr.le (norm_nonneg P)).mp hπ.ge
  have ϖ0 : ϖ ≠ 0 := by
    intro h
    have hz : ‖P‖ = 0 := by simp [P, h]
    exact hr.ne' (hP.symm.trans hz)
  have h11 : ‖(11 : ℂ_[11])‖ = r := by
    simpa [r] using (norm_p_eq_inv (p := 11) (F := ℂ_[11]))
  have congruent (I : ℕ) : 12 + 120 * I ≡ 12 [MOD 120] := by
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 120 I)).add_left 12
  have main (I : ℕ) :
      ‖coeff (12 + 120 * I) μ‖ ≤ r ^ (if I ≤ 1 then 0 else 1) := by
    let k := 12 + 120 * I
    let b : ℕ := if I ≤ 1 then 0 else 1
    have hk : 0 < k := by dsimp [k]; omega
    have hks : k - 1 + 1 = k := by omega
    have nk : 0 < ‖(k : ℂ_[11])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hk.ne')
    have ha : ‖(k : ℂ_[11])‖ = r ^ padicValNat 11 k :=
      norm_natCast_eq_inv_pow_padicValNat hk.ne'
    have hscale : coeff k μ = (11 : ℂ_[11]) * P ^ I * coeff k m := by
      have hϖ : ϖ ^ 12 ≠ 0 := pow_ne_zero _ ϖ0
      simp only [hμ, coeff_smul, coeff_rescale, congruencePart, coeff_mk, k,
        ite_eq_left (congruent I), smul_eq_mul, pow_add, pow_mul, P]
      field_simp
    change ‖coeff k μ‖ ≤ r ^ b
    apply (mul_le_mul_iff_left₀ nk).mp
    rw [← norm_mul, hscale]
    have hterm : 11 * P ^ I * coeff k m * (k : ℂ_[11]) =
        11 * P ^ I * coeff (k - 1) (d⁄dX m) := by
      have hcast : (↑(k - 1) : ℂ_[11]) + 1 = (k : ℂ_[11]) := by exact_mod_cast hks
      rw [coeff_derivative, hks, hcast]
      ring
    rw [hterm, hm, coeff_mul, mul_sum, mul_comm (r ^ b)]
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    rintro ⟨i, j⟩ hij
    have hij' : i + j = k - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hj : 120 ∣ j
    · obtain ⟨J, rfl⟩ := hj
      have hJ : J ≤ I := by dsimp [k] at hij'; omega
      have hi' : i = 11 + 120 * (I - J) := by dsimp [k] at hij'; omega
      have hc : ‖(i : ℂ_[11])‖ = r ^ padicValNat 11 i :=
        norm_natCast_eq_inv_pow_padicValNat (by omega)
      have hn' := mem_range_seriesToCp.mp hn (i - 1)
      have his : i - 1 + 1 = i := by omega
      have hic : (↑(i - 1) : ℂ_[11]) + 1 = (i : ℂ_[11]) := by exact_mod_cast his
      rw [coeff_derivative, his, hic, norm_mul, hc, mul_comm] at hn'
      have hw' := mem_range_seriesToCp.mp hw (120 * J)
      have hab : padicValNat 11 k + padicValNat 11 i + b ≤ I + 1 := by
        simpa only [k, hi', b] using primeEleven_valuation_sum hJ
      calc
        _ = r ^ (I + 1) * ‖coeff i n‖ * ‖coeff (120 * J) (d⁄dX Z)‖ := by
          simp only [norm_mul, norm_pow, h11, hP, pow_succ]
          ring
        _ ≤ r ^ (padicValNat 11 k + padicValNat 11 i + b) * ‖coeff i n‖ *
            ‖coeff (120 * J) (d⁄dX Z)‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hab) (norm_nonneg _))
            (norm_nonneg _)
        _ = (r ^ padicValNat 11 k * r ^ b) * (r ^ padicValNat 11 i * ‖coeff i n‖) *
            ‖coeff (120 * J) (d⁄dX Z)‖ := by rw [pow_add, pow_add]; ring
        _ ≤ (r ^ padicValNat 11 k * r ^ b) * 1 * 1 := by gcongr
        _ = _ := by rw [ha, mul_one, mul_one]
    · simp [coeff_derivative, hZ j hj, show 0 ≤ ‖(k : ℂ_[11])‖ * r ^ b by positivity]
  refine ⟨by simpa using main 0, by simpa using main 1, ?_⟩
  rw [mem_range_seriesToCp]
  intro k
  by_cases h12 : k = 12
  · simp [h12, coeff_X_pow]
  by_cases h132 : k = 132
  · simp [h132, coeff_X_pow]
  have hrest : ‖coeff k μ‖ ≤ r := by
    by_cases hk : k ≡ 12 [MOD 120]
    · obtain ⟨I, rfl⟩ := (modEq_iff_exists_eq_add (hk.symm.le_of_lt_add (by omega))).mp hk.symm
      have hI : ¬ I ≤ 1 := by omega
      simpa [hI] using main I
    · have hz : coeff k μ = 0 := by simp [hμ, congruencePart, hk]
      simpa [hz] using hr.le
  change ‖coeff k (P⁻¹ • (μ - coeff 12 μ • X ^ 12 - coeff 132 μ • X ^ 132))‖ ≤ 1
  simp only [coeff_smul, map_sub, coeff_X_pow, ite_eq_right h12, ite_eq_right h132, smul_eq_mul,
    mul_zero, sub_zero, norm_mul, norm_inv, hP]
  exact inv_mul_le_one_of_le₀ hrest hr.le
