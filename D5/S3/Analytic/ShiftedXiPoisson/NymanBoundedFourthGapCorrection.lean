/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Compute the signed lattice correction at bounded fourth-gap scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformFourthGap

/-! # Signed fourth-gap correction on bounded scales -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection

open Real Finset MeasureTheory
open NymanFiniteGapMovingDepth (positiveRemainder)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanThreeGapSplitting (rate)
open NymanUniformFourthGap (positiveRemainder_four_eq_simplex_power uniformPower
  uniformPower_continuous uniformNormalization uniformNormalization_bounds tetrahedron_volume_real)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isCompact)

private theorem exp_second_order {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - (1 + x + x ^ 2 / 2)| ≤ (2 / 9 : ℝ) * |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  convert h using 1
  ring

/-- Matching a nonnegative base through cubic error preserves the quadratic error after powering. -/
private theorem affine_power_signed_error {k : ℕ} {base linear shift bound cubic : ℝ}
    (hk : 0 < k) (hbase : 0 ≤ base) (hbound : 0 ≤ bound) (hcubic : 0 ≤ cubic)
    (hlinear : linear ≤ bound) (hshift : |shift| ≤ (k : ℝ))
    (hcap : base ≤ exp (bound / k))
    (hmatch : |base - exp (linear / k + shift / (k : ℝ) ^ 2)| ≤ cubic / (k : ℝ) ^ 3) :
    |base ^ k - exp linear * (1 + shift / k)| ≤
      (cubic * exp (bound + 1) + exp bound * shift ^ 2) / (k : ℝ) ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let x := linear / k + shift / (k : ℝ) ^ 2
  have habs : |shift / (k : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hk0, div_le_one hk0]
    exact hshift
  have hcoef : shift ≤ (k : ℝ) := (le_abs_self shift).trans hshift
  have hx : x ≤ (bound + 1) / k := by
    dsimp [x]
    rw [add_div]
    apply add_le_add (div_le_div_of_nonneg_right hlinear hk0.le)
    apply (div_le_div_iff₀ (sq_pos_of_pos hk0) hk0).2
    nlinarith [mul_le_mul_of_nonneg_right hcoef hk0.le]
  have hbase' : base ≤ exp ((bound + 1) / k) :=
    hcap.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hk0.le))
  have hmax : max |base| |exp x| ≤ exp ((bound + 1) / k) := by
    rw [abs_of_nonneg hbase, abs_of_pos (exp_pos x)]
    exact max_le hbase' (exp_le_exp.mpr hx)
  have hp : max |base| |exp x| ^ (k - 1) ≤ exp (bound + 1) := by
    calc
      _ ≤ exp ((bound + 1) / k) ^ (k - 1) :=
        pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hmax _
      _ = exp (((k - 1 : ℕ) : ℝ) * ((bound + 1) / k)) := (exp_nat_mul _ _).symm
      _ ≤ exp ((k : ℝ) * ((bound + 1) / k)) := by
        apply exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1)
          (by positivity)
      _ = exp (bound + 1) := by
        rw [show (k : ℝ) * ((bound + 1) / k) = bound + 1 by field_simp]
  have hpow : |base ^ k - (exp x) ^ k| ≤ cubic * exp (bound + 1) / (k : ℝ) ^ 2 := by
    calc
      _ ≤ |base - exp x| * (k : ℝ) * max |base| |exp x| ^ (k - 1) :=
        abs_pow_sub_pow_le base (exp x) k
      _ ≤ cubic / (k : ℝ) ^ 3 * k * exp (bound + 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hmatch hk0.le) hp
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have hexact : (exp x) ^ k = exp linear * exp (shift / k) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    dsimp [x]
    field_simp
  have hlin : |(exp x) ^ k - exp linear * (1 + shift / k)| ≤
      exp bound * shift ^ 2 / (k : ℝ) ^ 2 := by
    rw [hexact, ← mul_sub, abs_mul, abs_of_pos (exp_pos linear)]
    have he : |exp (shift / (k : ℝ)) - (1 + shift / k)| ≤ (shift / (k : ℝ)) ^ 2 := by
      convert Real.abs_exp_sub_one_sub_id_le habs using 1
      ring_nf
    calc
      _ ≤ exp bound * (shift / (k : ℝ)) ^ 2 :=
        mul_le_mul (exp_le_exp.mpr hlinear) he (abs_nonneg _) (by positivity)
      _ = _ := by rw [div_pow, mul_div_assoc]
  calc
    _ ≤ |base ^ k - (exp x) ^ k| + |(exp x) ^ k - exp linear * (1 + shift / k)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by simpa only [add_div] using add_le_add hpow hlin


private theorem exp_matched_quadratic {k x δ M : ℝ}
    (hk : 1 ≤ k) (hM : 0 ≤ M) (hkM : 2 * M ≤ k)
    (hx : |x| ≤ M) (hδ : |δ| ≤ M) :
    |exp (x / k + δ / k ^ 2) - (1 + x / k + (x ^ 2 / 2 + δ) / k ^ 2)| ≤
      ((2 / 9 : ℝ) * (2 * M) ^ 3 + (3 / 2) * M ^ 2) / k ^ 3 := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  let y := x / k + δ / k ^ 2
  have hSq : k ≤ k ^ 2 := by nlinarith
  have h1 : |y| ≤ (2 * M) / k := by
    dsimp [y]
    calc
      _ ≤ |x / k| + |δ / k ^ 2| := abs_add_le .. 
      _ = |x| / k + |δ| / k ^ 2 := by
        rw [abs_div, abs_div, abs_of_pos hk0, abs_of_pos (sq_pos_of_pos hk0)]
      _ ≤ M / k + M / k := by
        apply add_le_add (div_le_div_of_nonneg_right hx hk0.le)
        exact (div_le_div_of_nonneg_right hδ (sq_nonneg k)).trans
          (div_le_div_of_nonneg_left hM hk0 hSq)
      _ = _ := by ring
  have hy : |y| ≤ 1 := h1.trans ((div_le_one hk0).2 hkM)
  have htaylor : |exp y - (1 + y + y ^ 2 / 2)| ≤
      ((2 / 9 : ℝ) * (2 * M) ^ 3) / k ^ 3 := by
    refine (exp_second_order hy).trans ?_
    rw [mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by norm_num)
  have hdelta : |1 + y + y ^ 2 / 2 - (1 + x / k + (x ^ 2 / 2 + δ) / k ^ 2)| ≤
      ((3 / 2 : ℝ) * M ^ 2) / k ^ 3 := by
    rw [show 1 + y + y ^ 2 / 2 - (1 + x / k + (x ^ 2 / 2 + δ) / k ^ 2) =
        x * δ / k ^ 3 + δ ^ 2 / (2 * k ^ 4) by
      dsimp [y]
      field_simp
      ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hk0 3),
      abs_of_nonneg (sq_nonneg δ), abs_of_pos (by positivity : 0 < 2 * k ^ 4)]
    have hprod : |x| * |δ| ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul hx hδ (abs_nonneg _) hM
    have hδsq : δ ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have hpow : k ^ 3 ≤ k ^ 4 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hk
    have hlast := (div_le_div_of_nonneg_right hδsq (by positivity : 0 ≤ 2 * k ^ 4)).trans
      (div_le_div_of_nonneg_left (sq_nonneg M) (by positivity : 0 < 2 * k ^ 3)
        (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)))
    calc
      _ ≤ M ^ 2 / k ^ 3 + M ^ 2 / (2 * k ^ 3) :=
        add_le_add (div_le_div_of_nonneg_right hprod (by positivity)) hlast
      _ = _ := by ring
  conv_rhs => rw [add_div]
  exact (abs_sub_le _ (1 + y + y ^ 2 / 2) _).trans (add_le_add htaylor hdelta)


private theorem sum_weighted_abs_le {x a : Fin 3 → ℝ} {M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, |a i| ≤ M) :
    |∑ i, x i * a i| ≤ (∑ i, x i) * M := by
  calc
    _ ≤ ∑ i, |x i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, x i * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hx i)]
      exact mul_le_mul_of_nonneg_left (ha i) (hx i)
    _ = _ := by rw [Finset.sum_mul]

private theorem capped_power {k : ℕ} {z M : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
    (hcap : z ≤ exp (M / k)) : z ^ k ≤ exp M := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc
    _ ≤ exp (M / k) ^ k := pow_le_pow_left₀ hz hcap _
    _ = exp M := by
      rw [← exp_nat_mul, show (k : ℝ) * (M / k) = M by field_simp]

private theorem affine_tetrahedron_signed_pointwise (a : Fin 3 → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ i, |a i| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ) (x : Fin 3 → ℝ), 0 < k →
      0 ≤ lam → lam ≤ M → lam ≤ k → (∀ i, 0 ≤ x i) → (∑ i, x i) ≤ 1 →
      let slack := 1 - ∑ i, x i
      let leading := (∑ i, x i * a i) - lam * slack
      let correction := ((∑ i, x i * (a i)^2) - leading ^ 2) / 2
      let base := (∑ i, x i * exp (a i / (k : ℝ))) + slack * (1 - lam / k)
      exp leading ≤ exp M ∧ |correction| ≤ M ^ 2 ∧
        |base ^ k - exp leading * (1 + correction / k)| ≤ C / (k : ℝ) ^ 2 := by
  let L := M ^ 2
  let cubic := (2 / 9 : ℝ) * (M ^ 3 + (2 * L) ^ 3) + (3 / 2) * L ^ 2
  let large := cubic * exp (M + 1) + exp M * L ^ 2
  let small := exp M * (2 + L) * (2 * L) ^ 2
  have hM0 : 0 ≤ M := by linarith
  have hL : M ≤ L := by dsimp [L]; nlinarith
  have hlarge : 0 ≤ large := by dsimp [large, cubic, L]; positivity
  have hsmall : 0 ≤ small := by dsimp [small, L]; positivity
  refine ⟨large + small, add_nonneg hlarge hsmall, ?_⟩
  intro k lam x hk hLam hLamM hLamk hx hxs
  dsimp only
  let w := ∑ i, x i
  let slack := 1 - w
  let A := (∑ i, x i * a i) - lam * slack
  let B := (∑ i, x i * (a i)^2) / 2
  let Δ := B - A ^ 2 / 2
  let z := (∑ i, x i * exp (a i / (k : ℝ))) + slack * (1 - lam / k)
  change exp A ≤ exp M ∧ |((∑ i, x i * (a i)^2) - A ^ 2) / 2| ≤ M ^ 2 ∧
    |z ^ k - exp A * (1 + ((∑ i, x i * (a i)^2) - A ^ 2) / 2 / k)| ≤ _
  rw [show ((∑ i, x i * (a i)^2) - A ^ 2) / 2 = Δ by dsimp [Δ, B]; ring]
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hslack : 0 ≤ slack := sub_nonneg.mpr hxs
  have hA : |A| ≤ M := by
    calc
      _ ≤ |∑ i, x i * a i| + |lam * slack| := abs_sub _ _
      _ ≤ w * M + M * slack := by
        rw [abs_of_nonneg (mul_nonneg hLam hslack)]
        exact add_le_add (sum_weighted_abs_le hx ha)
          (mul_le_mul_of_nonneg_right hLamM hslack)
      _ = _ := by dsimp [slack]; ring
  have hB0 : 0 ≤ B := by
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)) (by norm_num)
  have hB : B ≤ L / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ ∑ i, x i * L := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hx i)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ = w * L := (Finset.sum_mul _ _ _).symm
      _ ≤ L := mul_le_of_le_one_left (sq_nonneg M) hxs
  have hAsq : A ^ 2 ≤ L := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hΔ : |Δ| ≤ L := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hB0, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 / 2)]
    linarith
  have hr0 : 0 ≤ 1 - lam / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk0).2 hLamk)
  have hr1 : 1 - lam / (k : ℝ) ≤ 1 := sub_le_self _ (div_nonneg hLam hk0.le)
  have hz0 : 0 ≤ z := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (exp_nonneg _))
    (mul_nonneg hslack hr0)
  have hzcap : z ≤ exp (M / k) := by
    have hexp1 : 1 ≤ exp (M / (k : ℝ)) := Real.one_le_exp (by positivity)
    calc
      _ ≤ (∑ i, x i * exp (M / (k : ℝ))) + slack * exp (M / (k : ℝ)) := by
        apply add_le_add _ (mul_le_mul_of_nonneg_left (hr1.trans hexp1) hslack)
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hx i)
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans (ha i)) hk0.le)
      _ = _ := by rw [← Finset.sum_mul]; dsimp [slack, w]; ring
  have hA' : A ≤ M := (le_abs_self _).trans hA
  refine ⟨exp_le_exp.mpr hA', hΔ, ?_⟩
  by_cases hl : 2 * L ≤ (k : ℝ)
  · have hMk : M ≤ (k : ℝ) := by linarith
    have hApprox :
        |z - (1 + A / k + B / (k : ℝ) ^ 2)| ≤ (2 / 9 : ℝ) * M ^ 3 / (k : ℝ) ^ 3 := by
      let error := fun i => exp (a i / (k : ℝ)) - (1 + a i / k + (a i / k)^2 / 2)
      have heq : z - (1 + A / k + B / (k : ℝ) ^ 2) = ∑ i, x i * error i := by
        simp only [z, A, B, slack, w, error, Fin.sum_univ_three]
        ring
      have he (i : Fin 3) : |error i| ≤ (2 / 9 : ℝ) * M ^ 3 / (k : ℝ) ^ 3 := by
        have hi : |a i / (k : ℝ)| ≤ M / k := by
          rw [abs_div, abs_of_pos hk0]
          exact div_le_div_of_nonneg_right (ha i) hk0.le
        refine (exp_second_order (hi.trans ((div_le_one hk0).2 hMk))).trans ?_
        rw [mul_div_assoc, ← div_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 3) (by norm_num)
      rw [heq]
      exact (sum_weighted_abs_le hx he).trans
        (mul_le_of_le_one_left (by positivity) hxs)
    have hExp := exp_matched_quadratic hk1 (sq_nonneg M) hl (hA.trans hL) hΔ
    have heq : A ^ 2 / 2 + Δ = B := by dsimp [Δ]; ring
    rw [heq] at hExp
    have hmatch : |z - exp (A / k + Δ / (k : ℝ) ^ 2)| ≤ cubic / (k : ℝ) ^ 3 := by
      refine (abs_sub_le _ (1 + A / k + B / (k : ℝ) ^ 2) _).trans ?_
      rw [abs_sub_comm _ (exp _)]
      convert add_le_add hApprox hExp using 1
      dsimp [cubic]
      ring
    have hpart := affine_power_signed_error hk hz0 hM0
      (show 0 ≤ cubic by dsimp [cubic, L]; positivity) hA'
      (hΔ.trans (by linarith)) hzcap hmatch
    refine hpart.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hterm : exp M * Δ ^ 2 ≤ exp M * L ^ 2 := by
      rw [← sq_abs Δ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔ 2) (exp_nonneg M)
    exact (add_le_add le_rfl hterm).trans (le_add_of_nonneg_right hsmall)
  · have hΔk : |Δ / (k : ℝ)| ≤ L := by
      rw [abs_div, abs_of_pos hk0]
      exact (div_le_div_of_nonneg_right hΔ hk0.le).trans
        (div_le_self (sq_nonneg M) hk1)
    have hbound : |z ^ k - exp A * (1 + Δ / k)| ≤ exp M * (2 + L) := by
      calc
        _ ≤ |z ^ k| + |exp A * (1 + Δ / k)| := abs_sub _ _
        _ ≤ exp M + exp M * (1 + L) := by
          rw [abs_of_nonneg (pow_nonneg hz0 _), abs_mul, abs_of_pos (exp_pos A)]
          exact add_le_add (capped_power hk hz0 hzcap)
            (mul_le_mul (exp_le_exp.mpr hA')
              ((abs_add_le _ _).trans (by simpa using add_le_add_left hΔk (1 : ℝ)))
              (abs_nonneg _) (exp_nonneg M))
        _ = _ := by ring
    refine hbound.trans ((le_div_iff₀ (sq_pos_of_pos hk0)).2 ?_)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ exp M * (2 + L)))
      (le_add_of_nonneg_left hlarge)
    exact pow_le_pow_left₀ hk0.le (le_of_lt (lt_of_not_ge hl)) 2

private theorem uniformNormalization_signed_bound (k : ℕ) (hk : 0 < k) :
    |uniformNormalization k - 1 - 6 / (k : ℝ)| ≤ 17 / (k : ℝ) ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hInv : 0 ≤ (1 : ℝ) / k := by positivity
  have hInv1 : (1 : ℝ) / k ≤ 1 := (div_le_one hk0).2 hk1
  have hEq : uniformNormalization k - 1 - 6 / (k : ℝ) =
      11 * (1 / (k : ℝ)) ^ 2 + 6 * (1 / (k : ℝ)) ^ 3 := by
    dsimp [uniformNormalization]
    field_simp
    ring
  rw [hEq, abs_of_nonneg (by positivity)]
  have hCube : (1 / (k : ℝ)) ^ 3 ≤ (1 / (k : ℝ)) ^ 2 := by
    rw [pow_succ _ 2]
    exact mul_le_of_le_one_right (sq_nonneg _) hInv1
  calc
    _ ≤ 17 * (1 / (k : ℝ)) ^ 2 := by linarith
    _ = _ := by rw [div_pow, one_pow, ← mul_div_assoc, mul_one]

private theorem signed_normalized_power {k : ℕ} {power leading correction M C : ℝ}
    (hk : 0 < k)
    (hlead₀ : 0 ≤ leading) (hlead : leading ≤ exp M) (hcorr : |correction| ≤ M ^ 2)
    (hpower : |power - leading * (1 + correction / k)| ≤ C / (k : ℝ) ^ 2) :
    |uniformNormalization k * power - leading * (1 + (6 + correction) / k)| ≤
      (24 * C + exp M * (17 + 23 * M ^ 2)) / (k : ℝ) ^ 2 := by
  let s := uniformNormalization k
  obtain ⟨hs, hsCap, hsErr⟩ := uniformNormalization_bounds k hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hstep : |(s - 1) * (correction / (k : ℝ))| ≤ 23 * M ^ 2 / (k : ℝ) ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hk0]
    calc
      _ ≤ (23 / (k : ℝ)) * (M ^ 2 / (k : ℝ)) :=
        mul_le_mul hsErr (div_le_div_of_nonneg_right hcorr hk0.le) (by positivity) (by positivity)
      _ = _ := by ring
  have hsecond : |(s - 1 - 6 / (k : ℝ)) + (s - 1) * (correction / (k : ℝ))| ≤
      (17 + 23 * M ^ 2) / (k : ℝ) ^ 2 := by
    exact (abs_add_le _ _).trans (by rw [add_div]; exact add_le_add (uniformNormalization_signed_bound k hk) hstep)
  have hEq : s * power - leading * (1 + (6 + correction) / k) =
      s * (power - leading * (1 + correction / k)) +
      leading * ((s - 1 - 6 / k) + (s - 1) * (correction / k)) := by ring
  rw [show uniformNormalization k = s from rfl, hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hlead₀]
  calc
    _ ≤ 24 * (C / (k : ℝ)^2) + exp M * ((17 + 23 * M ^ 2) / (k : ℝ)^2) :=
      add_le_add (mul_le_mul hsCap hpower (abs_nonneg _) (by norm_num))
        (mul_le_mul hlead hsecond (abs_nonneg _) (exp_nonneg M))
    _ = _ := by ring

/-- Signed fourth-gap lattice comparison on bounded scales at zero spectral argument. -/
theorem fourthGap_bounded_lattice_signed_correction (a : Fin 3 → ℝ) (cutoff : ℝ)
    (hcutoff : 0 ≤ cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (lam : ℝ), 0 < k →
      0 ≤ lam → lam ≤ cutoff → lam ≤ k →
      let r := 1 - lam / (k : ℝ)
      let linear := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
      let quadratic := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (linear x)^2) / 2
      |positiveRemainder [r, rate (a 0) k, rate (a 1) k, rate (a 2) k] k 0 / (k : ℝ)^3 -
        ((∫ x in simplexCoords 4, exp (linear x)) +
         (∫ x in simplexCoords 4, exp (linear x) * (6 + quadratic x)) / (k : ℝ))| ≤
        C / (k : ℝ)^2 := by
  let M := 1 + cutoff + ∑ i, |a i|
  have hSum : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have ha : ∀ i, |a i| ≤ M := by
    intro i
    have h := Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  obtain ⟨C, hC, hbound⟩ := affine_tetrahedron_signed_pointwise a hM ha
  let K := 24 * C + exp M * (17 + 23 * M ^ 2)
  refine ⟨K / 6, by dsimp [K]; positivity, ?_⟩
  intro k lam hk hlam hlamCutoff hlamk
  dsimp only
  let r := 1 - lam / (k : ℝ)
  let F := fun x : Fin 3 → ℝ => (∑ i, x i * a i) - lam * (1 - ∑ i, x i)
  let Q := fun x : Fin 3 → ℝ => ((∑ i, x i * (a i)^2) - (F x)^2) / 2
  let P := fun x : Fin 3 → ℝ => uniformNormalization k * uniformPower a k r x
  let T := fun x : Fin 3 → ℝ => exp (F x) * (1 + (6 + Q x) / (k : ℝ))
  let E := fun x : Fin 3 → ℝ => exp (F x)
  let B := fun x : Fin 3 → ℝ => exp (F x) * (6 + Q x)
  have hpoint : ∀ x ∈ simplexCoords 4, |P x - T x| ≤ K / (k : ℝ)^2 := by
    intro x hx
    have hcoords : (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 := hx
    have hlamM : lam ≤ M := by dsimp [M]; linarith
    obtain ⟨hF, hQ, hP⟩ := hbound k lam x hk hlam hlamM hlamk hcoords.1 hcoords.2
    exact signed_normalized_power hk (exp_nonneg _) hF hQ hP
  have hPint : IntegrableOn P (simplexCoords 4) :=
    ((uniformPower_continuous a k r).const_mul _).continuousOn.integrableOn_compact (simplexCoords_isCompact 4)
  have hEint : IntegrableOn E (simplexCoords 4) := by
    have hc : Continuous E := by unfold E F; fun_prop
    exact hc.continuousOn.integrableOn_compact (simplexCoords_isCompact 4)
  have hBint : IntegrableOn B (simplexCoords 4) := by
    have hc : Continuous B := by unfold B Q F; fun_prop
    exact hc.continuousOn.integrableOn_compact (simplexCoords_isCompact 4)
  have hT : T = fun x => E x + B x / (k : ℝ) := by
    funext x
    dsimp [T, E, B]
    ring
  have hTint : IntegrableOn T (simplexCoords 4) := by
    rw [hT]
    exact hEint.add (hBint.div_const _)
  have hTint_eq : (∫ x in simplexCoords 4, T x) =
      (∫ x in simplexCoords 4, E x) + (∫ x in simplexCoords 4, B x) / (k : ℝ) := by
    rw [hT, integral_add hEint (hBint.div_const _), integral_div]
  have hint :
      |(∫ x in simplexCoords 4, P x) - (∫ x in simplexCoords 4, T x)| ≤
        (K / 6) / (k : ℝ)^2 := by
    rw [← integral_sub hPint hTint]
    calc
      _ ≤ ∫ x in simplexCoords 4, |P x - T x| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (simplexCoords 4)) (fun x => P x - T x))
      _ ≤ ∫ _ : Fin 3 → ℝ in simplexCoords 4, K / (k : ℝ)^2 := by
        apply setIntegral_mono_on ((hPint.sub hTint).abs)
        · exact continuous_const.continuousOn.integrableOn_compact (simplexCoords_isCompact 4)
        · exact (simplexCoords_isCompact 4).measurableSet
        · exact hpoint
      _ = _ := by
        rw [setIntegral_const, measureReal_def, tetrahedron_volume_real]
        simp only [smul_eq_mul]
        ring
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hk0).2 hlamk)
  let tail := [rate (a 0) k, rate (a 1) k, rate (a 2) k]
  have hp : (r :: tail).Perm (tail ++ [r]) :=
    List.perm_append_comm (l₁ := [r]) (l₂ := tail)
  have hnonneg : ∀ x ∈ r :: tail, 0 ≤ x := by simp [tail, rate, hr, exp_nonneg]
  have hperm := positiveRemainder_perm hp hnonneg 0 le_rfl k
  have hpow (x : Fin 3 → ℝ) :
      (rate (a 0) k * x 0 + rate (a 1) k * x 1 + rate (a 2) k * x 2 +
        r * (1 - (x 0 + x 1 + x 2))) ^ k = uniformPower a k r x := by
    simp only [uniformPower, rate, Fin.sum_univ_three]
    congr 1
    ring
  have hExact := positiveRemainder_four_eq_simplex_power k (rate (a 0) k)
    (rate (a 1) k) (rate (a 2) k) r
  simp only [hpow] at hExact
  have hId : positiveRemainder (r :: tail) k 0 / (k : ℝ)^3 = ∫ x in simplexCoords 4, P x := by
    rw [hperm]
    change positiveRemainder [rate (a 0) k, rate (a 1) k, rate (a 2) k, r] k 0 /
      (k : ℝ)^3 = _
    rw [hExact]
    dsimp only [P]
    rw [integral_const_mul]
    dsimp [uniformNormalization]
    ring
  rw [hTint_eq, ← hId] at hint
  exact hint

end D5.S3.Analytic.ShiftedXiPoisson.NymanBoundedFourthGapCorrection
