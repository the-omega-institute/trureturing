/- GID: D5/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The compact theta coefficient estimate for primes at least five and exponent two. -/

import D5.S3.Zeros.GRH.Lib.CM.LocalHeight.IsogenyIntegrality
import D5.S3.Zeros.GRH.Lib.General.Algebra.JetChainRule

/-! Bounds for the two natural-number factors that arise when integrating the
product of a series with an integral derivative and a sparse integral derivative. -/

set_option autoImplicit false

open PowerSeries Nat Finset IsUltrametricDist

private theorem degree_lt_fourth_power {p Q I : ℕ} (hp : 5 ≤ p) (hQ : Q + 1 = p ^ 2)
    (hI : I ≤ 7) : p + 1 + Q * I < p ^ 4 := by
  have hpsq : p + 1 ≤ p ^ 2 := by nlinarith
  have hQsq : Q ≤ p ^ 2 := by omega
  have hmul : Q * I ≤ Q * 7 := Nat.mul_le_mul_left Q hI
  have hsmall : p + 1 + Q * I ≤ 8 * p ^ 2 := by omega
  have hlarge : 8 * p ^ 2 < p ^ 2 * p ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  exact hsmall.trans_lt (by simpa only [← pow_add] using hlarge)

private theorem degree_lt_half_index_power {p Q : ℕ} (hp : 5 ≤ p) (hQ : Q + 1 = p ^ 2)
    (I : ℕ) (hI : 6 ≤ I) : p + 1 + Q * I < p ^ (I / 2 + 1) := by
  induction I using Nat.strong_induction_on with
  | _ I ih =>
    by_cases h : I ≤ 7
    · rw [show I / 2 + 1 = 4 by omega]
      exact degree_lt_fourth_power hp hQ h
    · have hstep := ih (I - 2) (by omega) (by omega)
      have hsplit : I = (I - 2) + 2 := by omega
      have hmul : Q * I = Q * (I - 2) + 2 * Q := by
        conv_lhs => rw [hsplit]
        rw [Nat.mul_add, Nat.mul_comm Q 2]
      have htwo : 2 * Q ≤ 2 * (p + 1 + Q * (I - 2)) := by
        have hQle : Q ≤ Q * (I - 2) := by
          simpa using Nat.mul_le_mul_left Q (show 1 ≤ I - 2 by omega)
        omega
      calc
        p + 1 + Q * I ≤ 3 * (p + 1 + Q * (I - 2)) := by omega
        _ ≤ p * (p + 1 + Q * (I - 2)) := Nat.mul_le_mul_right _ (by omega)
        _ < p * p ^ ((I - 2) / 2 + 1) := Nat.mul_lt_mul_of_pos_left hstep (by omega)
        _ = p ^ (I / 2 + 1) := by
          rw [show I / 2 + 1 = ((I - 2) / 2 + 1) + 1 by omega]
          exact (_root_.pow_succ' p _).symm

private theorem valuation_lt_of_lt_pow {p n a : ℕ} [Fact p.Prime] (hn : 0 < n)
    (ha : n < p ^ a) : padicValNat p n < a := by
  by_contra! h
  exact (not_lt_of_ge (Nat.le_of_dvd hn ((padicValNat_dvd_iff_le hn.ne').mpr h))) ha

private theorem valuation_add_one_eq_zero {p n t : ℕ} (hp : 1 < p)
    (hn : n + 1 = p * t) : padicValNat p n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hsum : p ∣ n + 1 := hn ▸ dvd_mul_right p t
  exact (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp)
    ((Nat.dvd_add_iff_right hd).mpr hsum)

private theorem valuation_sum_small {p Q I J : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hQ : Q + 1 = p ^ 2) (hJ : J ≤ I) (hI : I ≤ 5) :
    padicValNat p (p + 1 + Q * I) + padicValNat p (p + Q * (I - J)) +
        (if I ≤ 1 then 0 else 1) ≤ I + 1 := by
  have hp' : 1 < p := by omega
  have hsucc : padicValNat p (p + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    exact (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp')
      ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)
  have hprod : p + 1 + Q = p * (p + 1) := by nlinarith
  have hnext : padicValNat p (p + 1 + Q) = 1 := by
    rw [hprod, padicValNat.mul (by omega) (by omega), padicValNat_self, hsucc, Nat.add_zero]
  have hi' : p + Q + 1 = p * (p + 1) := by omega
  by_cases hlow : I ≤ 1
  · have hi : padicValNat p (p + Q * (I - J)) ≤ 1 := by
      have hL : I - J ≤ 1 := by omega
      generalize I - J = L at hL ⊢
      interval_cases L
      · simp
      · simp [valuation_add_one_eq_zero hp' hi']
    interval_cases I
    · simp [hsucc]
    · simpa [hnext] using Nat.add_le_add_left hi 1
  · have hk : padicValNat p (p + 1 + Q * I) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have heq : p + 1 + Q * I + (I - 1) = p * (p * I + 1) := by
        have hmul := congrArg (fun n : ℕ => n * I) hQ
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_two, ← hmul]
        omega
      have hsum : p ∣ p + 1 + Q * I + (I - 1) := heq ▸ dvd_mul_right p (p * I + 1)
      exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < I - 1) (by omega : I - 1 < p))
        ((Nat.dvd_add_iff_right hd).mpr hsum)
    have hi_pos : 0 < p + Q * (I - J) := by omega
    have hi_le : Q * (I - J) ≤ Q * I := Nat.mul_le_mul_left Q (Nat.sub_le I J)
    have hi : padicValNat p (p + Q * (I - J)) ≤ I := by
      by_cases hthree : I ≤ 3
      · have hmul : Q * I ≤ Q * 3 := Nat.mul_le_mul_left Q hthree
        have hpsq : p ≤ p ^ 2 := by nlinarith
        have hbound : p + Q * (I - J) ≤ 4 * p ^ 2 := by omega
        have hpow : 4 * p ^ 2 < p ^ 3 := by
          rw [show p ^ 3 = p * p ^ 2 from _root_.pow_succ' p 2]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        have hv := valuation_lt_of_lt_pow hi_pos (hbound.trans_lt hpow)
        omega
      · have hbound := degree_lt_fourth_power hp hQ (show I ≤ 7 by omega)
        have hv := valuation_lt_of_lt_pow hi_pos
          (show p + Q * (I - J) < p ^ 4 by omega)
        omega
    simp only [hk, Nat.zero_add, ite_eq_right hlow]
    omega

private theorem inert_valuation_sum {p Q I J : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hQ : Q + 1 = p ^ 2) (hJ : J ≤ I) :
    padicValNat p (p + 1 + Q * I) + padicValNat p (p + Q * (I - J)) +
        (if I ≤ 1 then 0 else 1) ≤ I + 1 := by
  by_cases hI : 6 ≤ I
  · have hk := degree_lt_half_index_power hp hQ I hI
    have hi_le : Q * (I - J) ≤ Q * I := Nat.mul_le_mul_left Q (Nat.sub_le I J)
    have ha := valuation_lt_of_lt_pow (by omega) hk
    have hc := valuation_lt_of_lt_pow (by omega)
      (show p + Q * (I - J) < p ^ (I / 2 + 1) by omega)
    simp only [ite_eq_right (show ¬ I ≤ 1 by omega)]
    omega
  · exact valuation_sum_small hp hQ hJ (by omega)

/-- The compact derivative estimate at primes `p ≥ 5` with `Q + 1 = p ^ 2`. The rescaled
congruence part has integral coefficients in degrees `p + 1` and `p + p ^ 2`, and its remainder is
divisible by `ϖ ^ Q` in the ring of integral power series. -/
theorem norm_coeff_le_of_deriv_inert_coefficient {p Q : ℕ} [Fact (Nat.Prime p)]
    (hp : 5 ≤ p) (hQ : Q + 1 = p ^ 2)
    {ϖ : ℂ_[p]} (hπ : ‖ϖ ^ Q‖ ^ 2 = (p : ℝ)⁻¹ ^ 2)
    {m n Z μ : ℂ_[p]⟦X⟧} (hn : d⁄dX n ∈ seriesToCp.range)
    (hw : d⁄dX Z ∈ seriesToCp.range)
    (hZ : ∀ j, ¬ Q ∣ j → coeff (j + 1) Z = 0)
    (hm : d⁄dX m = n * d⁄dX Z)
    (hμ : μ = (ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ (congruencePart Q (p + 1) m)) :
    ‖coeff (p + 1) μ‖ ≤ 1 ∧ ‖coeff (p + p ^ 2) μ‖ ≤ 1 ∧
      (ϖ ^ Q)⁻¹ • (μ - coeff (p + 1) μ • X ^ (p + 1) - coeff (p + p ^ 2) μ • X ^ (p + p ^ 2)) ∈
        seriesToCp.range := by
  let P := ϖ ^ Q
  let r : ℝ := (p : ℝ)⁻¹
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hr : 0 < r := inv_pos.mpr hp_pos
  have hr1 : r ≤ 1 := (inv_le_one₀ hp_pos).mpr hp_real
  have hQgt : p + 1 < Q := by nlinarith
  have hQpos : 0 < Q := by omega
  have hdegrees : p + 1 + Q = p + p ^ 2 := by omega
  have hP : ‖P‖ = r := by
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg P) hr.le).mp hπ.le
    · exact (sq_le_sq₀ hr.le (norm_nonneg P)).mp hπ.ge
  have ϖ0 : ϖ ≠ 0 := by
    intro h
    have hz : ‖P‖ = 0 := by simp [P, h, hQpos.ne']
    exact hr.ne' (hP.symm.trans hz)
  have hnorm_p : ‖(p : ℂ_[p])‖ = r := by
    simpa [r] using (norm_p_eq_inv (p := p) (F := ℂ_[p]))
  have congruent (I : ℕ) : p + 1 + Q * I ≡ p + 1 [MOD Q] := by
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Q I)).add_left (p + 1)
  have main (I : ℕ) :
      ‖coeff (p + 1 + Q * I) μ‖ ≤ r ^ (if I ≤ 1 then 0 else 1) := by
    let k := p + 1 + Q * I
    let b : ℕ := if I ≤ 1 then 0 else 1
    have hk : 0 < k := by dsimp [k]; omega
    have hks : k - 1 + 1 = k := by omega
    have nk : 0 < ‖(k : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hk.ne')
    have ha : ‖(k : ℂ_[p])‖ = r ^ padicValNat p k :=
      norm_natCast_eq_inv_pow_padicValNat hk.ne'
    have hscale : coeff k μ = (p : ℂ_[p]) * P ^ I * coeff k m := by
      have hϖ : ϖ ^ (p + 1) ≠ 0 := pow_ne_zero _ ϖ0
      simp only [hμ, coeff_smul, coeff_rescale, congruencePart, coeff_mk, k,
        ite_eq_left (congruent I), smul_eq_mul, pow_add, pow_mul, P]
      field_simp <;> ring
    change ‖coeff k μ‖ ≤ r ^ b
    apply (mul_le_mul_iff_left₀ nk).mp
    rw [← norm_mul, hscale]
    have hterm : p * P ^ I * coeff k m * (k : ℂ_[p]) =
        p * P ^ I * coeff (k - 1) (d⁄dX m) := by
      have hcast : (↑(k - 1) : ℂ_[p]) + 1 = (k : ℂ_[p]) := by exact_mod_cast hks
      rw [coeff_derivative, hks, hcast]
      ring
    rw [hterm, hm, coeff_mul, mul_sum, mul_comm (r ^ b)]
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    rintro ⟨i, j⟩ hij
    have hij' : i + j = k - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hj : Q ∣ j
    · obtain ⟨J, rfl⟩ := hj
      have hJ : J ≤ I := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_left Q (show I + 1 ≤ J by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        dsimp [k] at hij'
        omega
      have hi' : i = p + Q * (I - J) := by
        have hsplit : Q * I = Q * J + Q * (I - J) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hJ]
        dsimp [k] at hij'
        omega
      have hc : ‖(i : ℂ_[p])‖ = r ^ padicValNat p i :=
        norm_natCast_eq_inv_pow_padicValNat (by omega)
      have hn' := mem_range_seriesToCp.mp hn (i - 1)
      have his : i - 1 + 1 = i := by omega
      have hic : (↑(i - 1) : ℂ_[p]) + 1 = (i : ℂ_[p]) := by exact_mod_cast his
      rw [coeff_derivative, his, hic, norm_mul, hc, mul_comm] at hn'
      have hw' := mem_range_seriesToCp.mp hw (Q * J)
      have hab : padicValNat p k + padicValNat p i + b ≤ I + 1 := by
        simpa only [k, hi', b] using inert_valuation_sum hp hQ hJ
      calc
        _ = r ^ (I + 1) * ‖coeff i n‖ * ‖coeff (Q * J) (d⁄dX Z)‖ := by
          simp only [norm_mul, norm_pow, hnorm_p, hP, pow_succ]
          ring
        _ ≤ r ^ (padicValNat p k + padicValNat p i + b) * ‖coeff i n‖ *
            ‖coeff (Q * J) (d⁄dX Z)‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hab) (norm_nonneg _))
            (norm_nonneg _)
        _ = (r ^ padicValNat p k * r ^ b) * (r ^ padicValNat p i * ‖coeff i n‖) *
            ‖coeff (Q * J) (d⁄dX Z)‖ := by rw [pow_add, pow_add]; ring
        _ ≤ (r ^ padicValNat p k * r ^ b) * 1 * 1 := by gcongr
        _ = _ := by rw [ha, mul_one, mul_one]
    · simp [coeff_derivative, hZ j hj, show 0 ≤ ‖(k : ℂ_[p])‖ * r ^ b by positivity]
  refine ⟨by simpa using main 0, by simpa [hdegrees] using main 1, ?_⟩
  rw [mem_range_seriesToCp]
  intro k
  by_cases hfirst : k = p + 1
  · simp [hfirst, coeff_X_pow, show 1 ≠ p ^ 2 by omega]
  by_cases hsecond : k = p + p ^ 2
  · simp [hsecond, coeff_X_pow, show p ≠ 1 by omega]
  have hrest : ‖coeff k μ‖ ≤ r := by
    by_cases hk : k ≡ p + 1 [MOD Q]
    · obtain ⟨I, rfl⟩ := (modEq_iff_exists_eq_add (hk.symm.le_of_lt_add (by omega))).mp hk.symm
      have hI : ¬ I ≤ 1 := by
        intro hI
        interval_cases I
        · exact hfirst (by simp)
        · exact hsecond (by simpa using hdegrees)
      simpa [hI] using main I
    · have hz : coeff k μ = 0 := by simp [hμ, congruencePart, hk]
      simpa [hz] using hr.le
  change ‖coeff k (P⁻¹ • (μ - coeff (p + 1) μ • X ^ (p + 1) -
    coeff (p + p ^ 2) μ • X ^ (p + p ^ 2)))‖ ≤ 1
  simp only [coeff_smul, map_sub, coeff_X_pow, ite_eq_right hfirst, ite_eq_right hsecond, smul_eq_mul,
    mul_zero, sub_zero, norm_mul, norm_inv, hP]
  exact inv_mul_le_one_of_le₀ hrest hr.le
