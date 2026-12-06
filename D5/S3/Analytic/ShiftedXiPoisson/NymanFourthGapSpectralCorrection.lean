/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Identify the signed spectral correction of the four-rate remainder. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapLatticeCorrection
import D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralTransfer

/-! The two-rate divided difference fixes the leading segment term in the
shifted three-rate remainder. The resolvent recurrence transfers that term to
the four-rate first correction uniformly in the spectral parameter. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection

open MeasureTheory Finset
open NymanThreeGapSplitting (rate envelope homogeneous_pair_le homogeneous_cons triangle simplexExp)
open NymanFiniteGapMovingDepth (positiveRemainder positiveRemainder_nonneg positiveRemainder_difference)
open NymanCriticalPairing (positiveRemainder_perm)
open NymanTwoGapSplitting (pair_sub_mul pair_equal exp_splitIntegral)
open NymanFiniteScaleTail (tetrahedronAverage)
open NymanSimplexEndpointRate (tetrahedronAverage_endpoint_rate)
open NymanFourthGapSpectralTransfer (fourthGap_uniform_spectral_error)
open NymanFourthGapLatticeCorrection (fourthGap_lattice_first_correction)
open scoped BigOperators

private theorem rate_second_order (a : ℝ) {k : ℕ} (hk : 0 < k) :
    |rate a k - 1 - a / (k : ℝ)| ≤
      (|a| ^ 2 * Real.exp |a|) / (k : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let x : ℝ := a / k
  have habs : |x| ≤ |a| := by
    dsimp [x]
    rw [abs_div, abs_of_pos hkR]
    exact div_le_self (abs_nonneg _) hkOne
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have h' : ‖(Real.exp x - 1 - x : ℝ)‖ ≤ |x| ^ 2 * Real.exp |x| := by
    norm_num [Finset.sum_range_succ, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs] at h ⊢
    have hrewrite : ((↑(Real.exp x) : ℂ) - (1 + ↑x)) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hrewrite, Complex.norm_real, Real.norm_eq_abs] at h
    simpa [sq_abs] using h
  change |Real.exp x - 1 - x| ≤ _
  calc
    _ ≤ |x| ^ 2 * Real.exp |x| := h'
    _ ≤ |x| ^ 2 * Real.exp |a| :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs) (sq_nonneg _)
    _ = _ := by
      dsimp [x]
      rw [abs_div, abs_of_pos hkR, div_pow, div_mul_eq_mul_div]


private theorem rate_first_order (a : ℝ) {k : ℕ} (hk : 0 < k) :
    |rate a k - 1| ≤ (|a| + |a| ^ 2 * Real.exp |a|) / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show rate a k - 1 = (rate a k - 1 - a / (k : ℝ)) + a / (k : ℝ) by ring]
  calc
    _ ≤ |rate a k - 1 - a / (k : ℝ)| + |a / (k : ℝ)| := abs_add_le _ _
    _ ≤ (|a| ^ 2 * Real.exp |a|) / (k : ℝ)^2 + |a| / (k : ℝ) := by
      rw [abs_div, abs_of_pos hkR]
      exact add_le_add (rate_second_order a hk) le_rfl
    _ ≤ (|a| ^ 2 * Real.exp |a|) / (k : ℝ) + |a| / (k : ℝ) := by
      refine add_le_add ?_ le_rfl
      apply div_le_div_of_nonneg_left (by positivity) hkR
      nlinarith [mul_nonneg hkR.le (sub_nonneg.mpr hkOne)]
    _ = _ := by ring

private theorem rate_pow_own_cutoff (a : ℝ) {k : ℕ} (hk : 0 < k) :
    rate a k ^ k = Real.exp a := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [rate, ← Real.exp_nat_mul]
  congr 1
  field_simp


private theorem pair_leading_segment (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 0 < k →
      |positiveRemainder [rate a k, rate b k] k 0 / (k : ℝ) -
        (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))| ≤ C / (k : ℝ) := by
  let M := envelope a b 0
  let Ea := |a| ^ 2 * Real.exp |a|
  let Eb := |b| ^ 2 * Real.exp |b|
  let Ba := |a| + Ea
  let Bb := |b| + Eb
  have hM : 0 ≤ M := Real.exp_nonneg _
  by_cases hab : a = b
  · subst b
    refine ⟨Real.exp a, Real.exp_nonneg _, ?_⟩
    intro k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have L : (∫ x in (0 : ℝ)..1, Real.exp (a * x + a * (1 - x))) = Real.exp a := by
      simpa [mul_comm] using exp_splitIntegral a a
    rw [L, pair_equal, rate_pow_own_cutoff a hk]
    simp only [zero_mul, add_zero, inv_one, mul_one, one_pow]
    rw [show Real.exp a * ((k : ℝ) + 1) / k - Real.exp a = Real.exp a / (k : ℝ) by
      field_simp; ring]
    rw [abs_of_nonneg (by positivity)]
  · refine ⟨(Real.exp a * Ba + Real.exp b * Bb + (Ea + Eb) * (2 * M)) /
      |a - b|, by dsimp [Ba, Bb, Ea, Eb]; positivity, ?_⟩
    intro k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
    let x := rate a k
    let y := rate b k
    let U := positiveRemainder [x, y] k 0 / (k : ℝ)
    let L := (∫ t in (0 : ℝ)..1, Real.exp (a * t + b * (1 - t)))
    change |U - L| ≤ _
    have hL : (a - b) * L = Real.exp a - Real.exp b := by
      unfold L
      simp_rw [mul_comm a, mul_comm b]
      rw [exp_splitIntegral, ite_eq_right hab]
      field_simp [sub_ne_zero.mpr hab]
    have hxy : (0 : ℝ) ≤ x ∧ 0 ≤ y := ⟨Real.exp_nonneg _, Real.exp_nonneg _⟩
    have hU : 0 ≤ U := div_nonneg
      (positiveRemainder_nonneg _ (by simp [hxy.1, hxy.2]) _ le_rfl _) hkR.le
    have hUb : |U| ≤ 2 * M := by
      rw [abs_of_nonneg hU]
      apply (div_le_iff₀ hkR).2
      have hp : positiveRemainder [x, y] k 0 ≤ ((k : ℝ) + 1) * M :=
        homogeneous_pair_le a b 0 (le_rfl : k ≤ k)
      exact hp.trans (by nlinarith [mul_nonneg hM (sub_nonneg.mpr hkOne)])
    have hp : ((k : ℝ) * (x - y)) * U = Real.exp a * x - Real.exp b * y := by
      have h := pair_sub_mul hxy.1 hxy.2 (le_rfl : (0 : ℝ) ≤ 0) k
      simp only [zero_mul, add_zero, inv_one, mul_one, pow_succ] at h
      rw [show x ^ k = Real.exp a from rate_pow_own_cutoff a hk,
        show y ^ k = Real.exp b from rate_pow_own_cutoff b hk] at h
      dsimp only [U]
      field_simp
      nlinarith [h]
    have hId : (a - b) * (U - L) =
        Real.exp a * (x - 1) - Real.exp b * (y - 1) +
          (-((k : ℝ) * ((x - 1 - a / k) - (y - 1 - b / k)))) * U := by
      have hh : (k : ℝ) * ((x - 1 - a / k) - (y - 1 - b / k)) =
          (k : ℝ) * (x - y) - (a - b) := by field_simp; ring
      rw [hh]
      nlinarith [hp, hL]
    have hdispₐ : |Real.exp a * (x - 1)| ≤ Real.exp a * Ba / (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (rate_first_order a hk) (Real.exp_nonneg _)
    have hdispᵦ : |Real.exp b * (y - 1)| ≤ Real.exp b * Bb / (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (rate_first_order b hk) (Real.exp_nonneg _)
    have htaylor : |(x - 1 - a / k) - (y - 1 - b / k)| ≤ (Ea + Eb) / (k : ℝ)^2 := by
      rw [add_div]
      exact (abs_sub _ _).trans (add_le_add (rate_second_order a hk) (rate_second_order b hk))
    have hprod : |(-((k : ℝ) * ((x - 1 - a / k) - (y - 1 - b / k)))) * U| ≤
        (Ea + Eb) * (2 * M) / (k : ℝ) := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hkR]
      calc
        _ ≤ ((k : ℝ) * ((Ea + Eb) / (k : ℝ)^2)) * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htaylor hkR.le) hUb (abs_nonneg _)
            (by dsimp [Ea, Eb]; positivity)
        _ = _ := by field_simp
    have hfinal := (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hdispₐ hdispᵦ)) hprod)
    rw [← hId, abs_mul] at hfinal
    have hn : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    rw [div_right_comm]
    apply (le_div_iff₀ hn).2
    rw [mul_comm]
    convert hfinal using 1
    ring


private theorem pair_zero_increment (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k n : ℕ), 0 < k → n ≤ k →
      |positiveRemainder [rate a k, rate b k] (n + 1) 0 -
        positiveRemainder [rate a k, rate b k] n 0| ≤ C := by
  let B := |a| + |a| ^ 2 * Real.exp |a|
  let M := envelope a b 0
  have hM : 0 ≤ M := Real.exp_nonneg _
  refine ⟨2 * B * M + Real.exp (2 * |b|), by dsimp [B]; positivity, ?_⟩
  intro k n hk hn
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let x := rate a k
  let y := rate b k
  let Q (m : ℕ) := positiveRemainder [x, y] m 0
  have Qpos : 0 ≤ Q n :=
    positiveRemainder_nonneg _ (by simp [x, y, rate, Real.exp_nonneg]) _ le_rfl _
  have hbound : Q n ≤ 2 * (k : ℝ) * M := by
    refine (homogeneous_pair_le a b 0 hn).trans ?_
    apply mul_le_mul_of_nonneg_right _ hM
    have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
    linarith
  have hpower : |y ^ (n + 1)| ≤ Real.exp (2 * |b|) := by
    rw [abs_of_nonneg (show 0 ≤ y ^ (n + 1) from pow_nonneg (Real.exp_nonneg _) _)]
    dsimp [y, rate]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnR : ((n + 1 : ℕ) : ℝ) ≤ 2 * k := by
      push_cast
      have hnR : (n : ℝ) ≤ k := by exact_mod_cast hn
      linarith
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) * (|b| / k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self b) hk₀.le) (by positivity)
      _ ≤ (2 * k) * (|b| / k) := mul_le_mul_of_nonneg_right hnR (by positivity)
      _ = _ := by field_simp
  have hstep : Q (n + 1) - Q n = (x - 1) * Q n + y ^ (n + 1) := by
    dsimp [Q]
    rw [positiveRemainder.eq_3, NymanTwoGapSplitting.singleton]
    simp only [zero_mul, add_zero, inv_one, mul_one]
    ring
  change |Q (n + 1) - Q n| ≤ _
  rw [hstep]
  calc
    _ ≤ |(x - 1) * Q n| + |y ^ (n + 1)| := abs_add_le _ _
    _ ≤ (B / (k : ℝ)) * (2 * k * M) + Real.exp (2 * |b|) := by
      rw [abs_mul, abs_of_nonneg Qpos]
      exact add_le_add
        (mul_le_mul (rate_first_order a hk) hbound Qpos (by dsimp [B]; positivity)) hpower
    _ = _ := by field_simp


private theorem shifted_pair_segment (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k j : ℕ), 0 < k → j ≤ k + 1 →
      |positiveRemainder [rate a k, rate b k] (k + 1 - j) 0 -
        (k : ℝ) * (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))| ≤
      C * (1 + (j : ℝ)) := by
  obtain ⟨D, hD, hseg⟩ := pair_leading_segment a b
  obtain ⟨E, hE, hinc⟩ := pair_zero_increment a b
  refine ⟨D + E, add_nonneg hD hE, ?_⟩
  intro k j hk hj
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let Q (n : ℕ) := positiveRemainder [rate a k, rate b k] n 0
  let L := (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))
  have hbase : |Q k - (k : ℝ) * L| ≤ D := by
    have h : |Q k / (k : ℝ) - L| ≤ D / (k : ℝ) := hseg k hk
    rw [show Q k / (k : ℝ) - L = (Q k - (k : ℝ) * L) / (k : ℝ) by field_simp,
      abs_div, abs_of_pos hkR] at h
    exact (div_le_div_iff_of_pos_right hkR).1 h
  have hshift : |Q (k + 1 - j) - Q k| ≤ E * (1 + (j : ℝ)) := by
    cases j with
    | zero =>
      simpa using hinc k k hk le_rfl
    | succ j =>
      have hm : k + 1 - (j + 1) ≤ k := by omega
      have hd := dist_le_Ico_sum_of_dist_le (f := Q) (d := fun _ => E) hm
        (fun {i} _ hi => by
          rw [dist_comm, Real.dist_eq]
          exact hinc k i hk hi.le)
      rw [Real.dist_eq, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hd
      refine hd.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by push_cast; exact_mod_cast (show k - (k - j) ≤ 1 + (j + 1) by omega)) hE
  change |Q (k + 1 - j) - (k : ℝ) * L| ≤ _
  calc
    _ ≤ |Q (k + 1 - j) - Q k| + |Q k - (k : ℝ) * L| := abs_sub_le ..
    _ ≤ E * (1 + (j : ℝ)) + D := add_le_add hshift hbase
    _ ≤ _ := by nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) j)]


private theorem geom_shifted_sum {r L C : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hC : 0 ≤ C) (k : ℕ) (F : ℕ → ℝ)
    (hF : ∀ j ≤ k + 1, |F j - (k : ℝ) * L| ≤ C * (1 + (j : ℝ))) :
    |(∑ j ∈ range (k + 2), (1 - r) * r ^ j * F j) - (k : ℝ) * L| ≤
      (C + |L|) / (1 - r) := by
  let W (j : ℕ) := (1 - r) * r ^ j
  let G (j : ℕ) := if j ≤ k + 1 then F j else 0
  let M := C + |L|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hW (j : ℕ) : 0 ≤ W j := by dsimp [W]; positivity
  have hG (j : ℕ) : |G j - (k : ℝ) * L| ≤ M * (1 + (j : ℝ)) := by
    by_cases hj : j ≤ k + 1
    · rw [show G j = F j by simp [G, hj]]
      exact (hF j hj).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
    · rw [show G j = 0 by simp [G, hj], zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k)]
      have hkj : (k : ℝ) ≤ 1 + (j : ℝ) := by
        exact_mod_cast (show k ≤ 1 + j by omega)
      calc
        _ ≤ (1 + (j : ℝ)) * |L| := mul_le_mul_of_nonneg_right hkj (abs_nonneg _)
        _ = |L| * (1 + (j : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)
  have hmass : HasSum W 1 := by
    have h := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (1 - r)
    convert h using 1
    field_simp
  have hweight : HasSum (fun j : ℕ => W j * (1 + (j : ℝ))) (1 / (1 - r)) := by
    have hn : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr₀] using hr₁
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left (1 - r)
    convert h using 1
    · ext j
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      dsimp [W]
      ring
    · norm_num
      field_simp
  have hfinite : HasSum (fun j => W j * G j) (∑ j ∈ range (k + 2), W j * F j) := by
    have h : HasSum (fun j => W j * G j) (∑ j ∈ range (k + 2), W j * G j) :=
      hasSum_sum_of_ne_finset_zero (s := range (k + 2)) (f := fun j => W j * G j) (by
        intro j hj
        have hj' : ¬ j ≤ k + 1 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        simp [G, hj'])
    convert h using 1
    apply sum_congr rfl
    intro j hj
    simp [G, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  have herr := hfinite.sub (hmass.mul_right ((k : ℝ) * L))
  rw [one_mul] at herr
  have hnorm (j : ℕ) : ‖W j * G j - W j * ((k : ℝ) * L)‖ ≤
      M * (W j * (1 + (j : ℝ))) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW j)]
    calc
      _ ≤ W j * (M * (1 + (j : ℝ))) := mul_le_mul_of_nonneg_left (hG j) (hW j)
      _ = _ := by ring
  have hscaled := hweight.mul_left M
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hscaled.summable
  change |(∑ j ∈ range (k + 2), W j * F j) - (k : ℝ) * L| ≤ _
  rw [← herr.tsum_eq]
  calc
    _ ≤ ∑' j, ‖W j * G j - W j * ((k : ℝ) * L)‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j : ℕ, M * (W j * (1 + (j : ℝ))) := hsum.tsum_le_tsum hnorm hscaled.summable
    _ = _ := by rw [hscaled.tsum_eq, mul_one_div]


private theorem rate_normalized_le (a : ℝ) {k : ℕ} (hk : 0 < k) (tail : List ℝ)
    (htail : ∀ t ∈ tail, 0 ≤ t) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) * positiveRemainder (rate a k :: tail) n s ≤
      Real.exp |a| * positiveRemainder (rate a k :: tail) n 0 := by
  let x := rate a k
  let E := Real.exp |a|
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 ≤ x := Real.exp_nonneg _
  have hpos : ∀ t ∈ x :: tail, 0 ≤ t := by
    simpa [List.mem_cons, forall_eq_or_imp, hx] using htail
  have hEx : 1 ≤ E * x := by
    dsimp [E, x, rate]
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hdiv : |a / (k : ℝ)| ≤ |a| := by
      rw [abs_div, abs_of_pos hkR]
      exact div_le_self (abs_nonneg _) hkOne
    linarith [neg_abs_le (a / (k : ℝ))]
  have hE : 1 ≤ E := by simp [E]
  have hscale : 1 + s ≤ E * (1 + s * x) := by
    nlinarith [mul_le_mul_of_nonneg_left hEx hs]
  have heq := positiveRemainder_difference (x :: tail) hpos s hs n
  rw [positiveRemainder.eq_3] at heq
  have hbound : (1 + s * x) * positiveRemainder (x :: tail) n s ≤
      positiveRemainder (x :: tail) n 0 := by
    nlinarith [mul_nonneg hs (positiveRemainder_nonneg tail htail s hs (n + 1))]
  calc
    _ ≤ (E * (1 + s * x)) * positiveRemainder (x :: tail) n s :=
      mul_le_mul_of_nonneg_right hscale (positiveRemainder_nonneg _ hpos s hs n)
    _ = E * ((1 + s * x) * positiveRemainder (x :: tail) n s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)


private theorem shifted_three_zero (a b : ℝ) :
    let L := (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 0 < k → 0 ≤ r → r < 1 →
      |(1 - r) * positiveRemainder [r, rate a k, rate b k] (k + 1) 0 / (k : ℝ) - L| ≤
        C / ((k : ℝ) * (1 - r)) := by
  dsimp
  let L := (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))
  obtain ⟨C, hC, hpair⟩ := shifted_pair_segment a b
  refine ⟨C + |L|, by positivity, ?_⟩
  intro k r hk hr hr'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let F (j : ℕ) := positiveRemainder [rate a k, rate b k] (k + 1 - j) 0
  have hs := geom_shifted_sum hr hr' hC k F (hpair k · hk ·)
  have heq : (∑ j ∈ range (k + 2), (1 - r) * r ^ j * F j) =
      (1 - r) * positiveRemainder [r, rate a k, rate b k] (k + 1) 0 := by
    rw [homogeneous_cons, mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [F]
    ring
  rw [heq] at hs
  change |(1 - r) * positiveRemainder [r, rate a k, rate b k] (k + 1) 0 / (k : ℝ) - L| ≤ _
  rw [show (1 - r) * positiveRemainder [r, rate a k, rate b k] (k + 1) 0 / (k : ℝ) - L =
      ((1 - r) * positiveRemainder [r, rate a k, rate b k] (k + 1) 0 - (k : ℝ) * L) /
        (k : ℝ) by field_simp, abs_div, abs_of_pos hkR, mul_comm (k : ℝ) (1 - r), ← div_div]
  exact div_le_div_of_nonneg_right hs hkR.le


private theorem shifted_pair_weighted_cap (b : ℝ) {k : ℕ} (hk : 0 < k)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (1 - r) * positiveRemainder [r, rate b k] (k + 1) 0 ≤ Real.exp (2 * |b|) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let y := rate b k
  let C := Real.exp (2 * |b|)
  have hpow {n : ℕ} (hn : n ≤ k + 1) : y ^ n ≤ C := by
    dsimp [y, rate, C]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnR : (n : ℝ) ≤ 2 * k := by
      have hnR : (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hn
      linarith
    calc
      _ ≤ (n : ℝ) * (|b| / k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self b) hk₀.le) (by positivity)
      _ ≤ (2 * k) * (|b| / k) := mul_le_mul_of_nonneg_right hnR (by positivity)
      _ = _ := by field_simp
  rw [homogeneous_cons, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (k + 2), ((1 - r) * r ^ j) * C := by
      apply sum_le_sum
      intro j _
      rw [NymanTwoGapSplitting.singleton]
      simp only [zero_mul, add_zero, inv_one, mul_one]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow (Nat.sub_le _ _)) (by positivity)
    _ = ((1 - r) * ∑ j ∈ range (k + 2), r ^ j) * C := by
      rw [← sum_mul, mul_sum]
    _ ≤ 1 * C := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      rw [mul_comm (1 - r), geom_sum_mul_neg r]
      exact sub_le_self _ (pow_nonneg hr _)
    _ = _ := one_mul _

private theorem shifted_three_spectral (a b : ℝ) :
    let L := (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r < 1 → 0 ≤ s →
      |(1 - r) * (1 + s) * positiveRemainder [r, rate a k, rate b k] (k + 1) s /
        (k : ℝ) - L| ≤ C / ((k : ℝ) * (1 - r)) := by
  dsimp
  let L := (∫ x in (0 : ℝ)..1, Real.exp (a * x + b * (1 - x)))
  obtain ⟨C, hC, hzero⟩ := shifted_three_zero a b
  let B := |a| + |a|^2 * Real.exp |a|
  let E := Real.exp |a|
  let M := Real.exp (2 * |b|)
  refine ⟨C + B * (E * (|L| + C)) + M, by dsimp [B, E, M]; positivity, ?_⟩
  intro k r s hk hr hr' hs
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let x := rate a k
  let y := rate b k
  let W : ℝ := (1 - r) / (k : ℝ)
  let Δ : ℝ := (k : ℝ) * (1 - r)
  let P (t : ℝ) := positiveRemainder [r, x, y] (k + 1) t
  let Q (n : ℕ) (t : ℝ) := positiveRemainder [r, y] n t
  let U := W * ((1 + s) * P s)
  let Z := W * P 0
  let q := s / (1 + s)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hgap : Δ ≤ (k : ℝ) := by dsimp [Δ]; nlinarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; exact (div_le_one (by positivity)).2 (by linarith)
  have hpos : ∀ t ∈ [r, x, y], 0 ≤ t := by simp [x, y, rate, hr, Real.exp_nonneg]
  have hpair : ∀ t ∈ [r, y], 0 ≤ t := by simp [y, rate, hr, Real.exp_nonneg]
  have hp (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      positiveRemainder [r, x, y] n t = positiveRemainder [x, r, y] n t :=
    positiveRemainder_perm (List.Perm.swap x r [y]) hpos t ht n
  have hstep : U - Z = -q * ((x - 1) * U) - W * (s * Q (k + 2) s) := by
    have hd := positiveRemainder_difference [r, x, y] hpos s hs (k + 1)
    have hQeq : positiveRemainder [x, r, y] (k + 1 + 1) s =
        positiveRemainder [r, y] (k + 1 + 1) s +
          x * positiveRemainder [x, r, y] (k + 1) s := by rw [positiveRemainder.eq_3]
    rw [hp s hs (k + 1 + 1), hQeq, ← hp s hs (k + 1)] at hd
    have hd' : P 0 - P s = s * (Q (k + 2) s + x * P s) := hd
    have he : q * (1 + s) = s := by dsimp [q]; field_simp
    have hx : q * ((x - 1) * U) = W * (s * (x - 1) * P s) := by
      dsimp only [U]
      calc
        _ = (q * (1 + s)) * (W * (x - 1) * P s) := by ring
        _ = _ := by rw [he]; ring
    rw [neg_mul, hx]
    dsimp only [U, Z]
    linear_combination -W * hd'
  have hZ : |Z - L| ≤ C / Δ := by
    simpa [Z, W, P, Δ, L, div_mul_eq_mul_div] using hzero k r hk hr hr'
  have hUpos : 0 ≤ U := by
    exact mul_nonneg hW (mul_nonneg (by positivity) (positiveRemainder_nonneg _ hpos s hs _))
  have hU : U ≤ E * Z := by
    have h := rate_normalized_le a hk [r, y] hpair (k + 1) hs
    rw [← hp s hs (k + 1), ← hp 0 le_rfl (k + 1)] at h
    calc
      _ ≤ W * (E * P 0) := mul_le_mul_of_nonneg_left h hW
      _ = _ := by dsimp only [Z]; ring
  have hZU : Z ≤ |L| + C / Δ := by
    linarith [(le_abs_self (Z - L)).trans hZ, le_abs_self L]
  have hproduct : |q * ((x - 1) * U)| ≤ B * (E * (|L| + C)) / Δ := by
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rw [abs_mul, abs_of_nonneg hq, abs_mul, abs_of_nonneg hUpos]
    calc
      _ ≤ |x - 1| * U := mul_le_of_le_one_left (by positivity) hq₁
      _ ≤ (B / (k : ℝ)) * (E * (|L| + C / Δ)) :=
        mul_le_mul (rate_first_order a hk) (hU.trans (mul_le_mul_of_nonneg_left hZU hE))
          hUpos (by positivity)
      _ = (B * (E * |L|)) / (k : ℝ) + ((B * (E * C)) / (k : ℝ)) / Δ := by ring
      _ ≤ (B * (E * |L|)) / Δ + (B * (E * C)) / Δ := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by positivity) hΔ hgap
        · exact div_le_div_of_nonneg_right (div_le_self (by positivity) hk₁) hΔ.le
      _ = _ := by ring
  have hpairTerm : |W * (s * Q (k + 2) s)| ≤ M / Δ := by
    have hd := positiveRemainder_difference [r, y] hpair s hs (k + 1)
    have hQ : s * Q (k + 2) s ≤ Q (k + 1) 0 := by
      have hn := positiveRemainder_nonneg _ hpair s hs (k + 1)
      exact (show s * Q (k + 2) s = Q (k + 1) 0 - Q (k + 1) s from hd.symm).trans_le
        (sub_le_self _ hn)
    rw [abs_of_nonneg (mul_nonneg hW (mul_nonneg hs (positiveRemainder_nonneg _ hpair s hs _)))]
    calc
      _ ≤ W * Q (k + 1) 0 := mul_le_mul_of_nonneg_left hQ hW
      _ = ((1 - r) * Q (k + 1) 0) / (k : ℝ) := by dsimp [W]; ring
      _ ≤ M / (k : ℝ) := div_le_div_of_nonneg_right (shifted_pair_weighted_cap b hk hr hr') hk₀.le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) hΔ hgap
  rw [show (1 - r) * (1 + s) * P s / (k : ℝ) = U by dsimp [U, W]; ring]
  calc
    |U - L| ≤ |U - Z| + |Z - L| := abs_sub_le ..
    _ ≤ (B * (E * (|L| + C)) / Δ + M / Δ) + C / Δ := by
      apply add_le_add _ hZ
      rw [hstep, neg_mul, sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      simpa only [abs_neg] using add_le_add hproduct hpairTerm
    _ = _ := by ring


private theorem normalized_spectral_step (r x y z s : ℝ) (k : ℕ)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    let P := positiveRemainder [r, x, y, z] k
    let Q := positiveRemainder [r, y, z] (k + 1)
    let W := (1 - r) / (k : ℝ) ^ 2
    let q := s / (1 + s)
    W * ((1 + s) * P s) = W * P 0 -
      q * ((x - 1) * (W * ((1 + s) * P s)) + W * ((1 + s) * Q s)) := by
  dsimp
  have h₄ : ∀ u ∈ [r, x, y, z], 0 ≤ u := by simp [hr, hx, hy, hz]
  have hperm (n : ℕ) :
      positiveRemainder [r, x, y, z] n s = positiveRemainder [x, r, y, z] n s :=
    positiveRemainder_perm (List.Perm.swap x r [y, z]) h₄ s hs n
  have h := positiveRemainder_difference [r, x, y, z] h₄ s hs k
  rw [hperm (k + 1), positiveRemainder.eq_3, ← hperm k] at h
  have hden : 1 + s ≠ 0 := by positivity
  have hq : s / (1 + s) * (1 + s) = s := div_mul_cancel₀ _ hden
  rw [show (x - 1) * ((1 - r) / (k : ℝ) ^ 2 *
      ((1 + s) * positiveRemainder [r, x, y, z] k s)) +
      (1 - r) / (k : ℝ) ^ 2 * ((1 + s) * positiveRemainder [r, y, z] (k + 1) s) =
      (1 + s) * ((1 - r) / (k : ℝ) ^ 2 *
      ((x - 1) * positiveRemainder [r, x, y, z] k s +
        positiveRemainder [r, y, z] (k + 1) s)) by ring,
    ← mul_assoc (s / (1 + s)) (1 + s), hq]
  linear_combination -(1 - r) / (k : ℝ) ^ 2 * h


/-- A first-order spectral transfer with uniformly bounded interpolation weight. -/
private theorem spectral_transfer {k Δ q x U Z V A B α L M N T E F : ℝ}
    (hΔ : 0 < Δ) (hΔk : Δ ≤ k) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hstep : U = Z - q * ((x - 1) * U + V / k))
    (hzero : |Z - (A + B / k)| ≤ M / Δ ^ 2)
    (hdisp : |x - 1| ≤ N / Δ)
    (hface : |U - A| ≤ T / Δ)
    (hlinear : |x - 1 - α / k| ≤ E / Δ ^ 2)
    (hside : |V - L| ≤ F / Δ) :
    |U - (A + (B - q * (α * A + L)) / k)| ≤
      (M + (N * T + E * |A| + F)) / Δ ^ 2 := by
  have hk : 0 < k := hΔ.trans_le hΔk
  have hdecomp :
      U - (A + (B - q * (α * A + L)) / k) =
        (Z - (A + B / k)) -
          q * ((x - 1) * (U - A) + (x - 1 - α / k) * A + (V - L) / k) := by
    calc
      _ = (Z - q * ((x - 1) * U + V / k)) -
          (A + (B - q * (α * A + L)) / k) := by
            nth_rw 1 [hstep]
      _ = _ := by ring
  have hcross : |(x - 1) * (U - A)| ≤ N * T / Δ ^ 2 := by
    rw [abs_mul, pow_two Δ, ← div_mul_div_comm]
    exact mul_le_mul hdisp hface (abs_nonneg _) ((abs_nonneg _).trans hdisp)
  have htaylor : |(x - 1 - α / k) * A| ≤ (E * |A|) / Δ ^ 2 := by
    rw [abs_mul, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hlinear (abs_nonneg _)
  have hboundary : |(V - L) / k| ≤ F / Δ ^ 2 := by
    rw [abs_div, abs_of_pos hk, pow_two Δ, ← div_div]
    exact (div_le_div_of_nonneg_right hside hk.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hside) hΔ hΔk)
  have hsum :
      |(x - 1) * (U - A) + (x - 1 - α / k) * A + (V - L) / k| ≤
        (N * T + E * |A| + F) / Δ ^ 2 := by
    calc
      _ ≤ |(x - 1) * (U - A) + (x - 1 - α / k) * A| + |(V - L) / k| := abs_add_le ..
      _ ≤ (N * T / Δ ^ 2 + E * |A| / Δ ^ 2) + F / Δ ^ 2 :=
        add_le_add ((abs_add_le ..).trans (add_le_add hcross htaylor)) hboundary
      _ = _ := by ring
  rw [hdecomp]
  calc
    _ ≤ |Z - (A + B / k)| +
        |q * ((x - 1) * (U - A) + (x - 1 - α / k) * A + (V - L) / k)| := abs_sub _ _
    _ ≤ M / Δ ^ 2 + (N * T + E * |A| + F) / Δ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hq]
      refine add_le_add hzero ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans hsum
    _ = _ := by ring


private theorem spectral_lattice_leading (a b c : ℝ) :
    let A := ∫ u in triangle, simplexExp a b c u
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r < 1 → 0 ≤ s →
      let Δ := (k : ℝ) * (1 - r)
      |(1 - r) * (1 + s) * positiveRemainder [r, rate a k, rate b k, rate c k] k s /
        (k : ℝ)^2 - A| ≤ C / Δ := by
  dsimp
  obtain ⟨C, hC, hspec⟩ := fourthGap_uniform_spectral_error a b c
  obtain ⟨E, hE, hend⟩ := tetrahedronAverage_endpoint_rate a b c
  refine ⟨C + E / 2, by positivity, ?_⟩
  intro k r s hk hr hr' hs
  let A := ∫ u in triangle, simplexExp a b c u
  let Δ := (k : ℝ) * (1 - r)
  let P := positiveRemainder [r, rate a k, rate b k, rate c k] k s
  let T := tetrahedronAverage a b c (-Δ)
  let U := (1 - r) * (1 + s) * P / (k : ℝ)^2
  let Q := Δ * T / 6
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔk : Δ ≤ (k : ℝ) := by dsimp [Δ]; nlinarith
  have hcomp : |U - Q| ≤ C / Δ := by
    have h := hspec k r s hk hr hr'.le hs
    change (1 + Δ) * |(1 + s) * (P / (k : ℝ)^3) - T / 6| ≤ C / (k : ℝ) at h
    rw [show U - Q = Δ * ((1 + s) * (P / (k : ℝ)^3) - T / 6) by
      dsimp [U, Q, Δ]; field_simp, abs_mul, abs_of_pos hΔ]
    calc
      _ ≤ (1 + Δ) * |(1 + s) * (P / (k : ℝ)^3) - T / 6| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ C / (k : ℝ) := h
      _ ≤ C / Δ := div_le_div_of_nonneg_left hC hΔ hΔk
  have hQ : |Q - A| ≤ (E / 2) / Δ := by
    have h := hend Δ hΔ.le
    change |Δ * T / 3 - 2 * A| ≤ E / (1 + Δ) at h
    rw [show Δ * T / 3 - 2 * A = 2 * (Q - A) by dsimp [Q]; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    have h' : |Q - A| ≤ (E / 2) / (1 + Δ) := by
      rw [div_right_comm]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by linarith)
    exact h'.trans (div_le_div_of_nonneg_left (by positivity) hΔ (by linarith))
  change |U - A| ≤ _
  calc
    _ ≤ |U - Q| + |Q - A| := abs_sub_le ..
    _ ≤ C / Δ + (E / 2) / Δ := add_le_add hcomp hQ
    _ = _ := by ring

theorem fourthGap_spectral_first_correction (a b c : ℝ) :
    let A := ∫ u in triangle, simplexExp a b c u
    let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1 - t))
    let S := L a b + L b c + L c a
    let D := L a b + c * A
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r s : ℝ), 0 < k → 0 ≤ r → r < 1 → 0 ≤ s →
      |(1 - r) * (1 + s) * positiveRemainder [r, rate a k, rate b k, rate c k] k s / (k : ℝ)^2 -
        (A + (S / 2 - r / (1 - r) * D - (s / (1 + s)) * (a * A + L b c)) / k)| ≤
        C / ((k : ℝ) * (1 - r))^2 := by
  dsimp
  let A := ∫ u in triangle, simplexExp a b c u
  let L := fun x y : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (x * t + y * (1 - t))
  let S := L a b + L b c + L c a
  let D := L a b + c * A
  let E := |a| ^ 2 * Real.exp |a|
  let N := |a| + E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨C, hC, hzero⟩ := fourthGap_lattice_first_correction a b c
  obtain ⟨T, hT, hface⟩ := spectral_lattice_leading a b c
  obtain ⟨F, hF, hside⟩ := shifted_three_spectral b c
  refine ⟨C + (N * T + E * |A| + F), by positivity, ?_⟩
  intro k r s hk hr hr' hs
  let x := rate a k
  let y := rate b k
  let z := rate c k
  let P := positiveRemainder [r, x, y, z] k
  let Q := positiveRemainder [r, y, z] (k + 1)
  let Δ := (k : ℝ) * (1 - r)
  let U := (1 - r) * (1 + s) * P s / (k : ℝ)^2
  let Z := (1 - r) * P 0 / (k : ℝ)^2
  let V := (1 - r) * (1 + s) * Q s / (k : ℝ)
  let q := s / (1 + s)
  let B := S / 2 - r / (1 - r) * D
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔk : Δ ≤ (k : ℝ) := by dsimp [Δ]; nlinarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; exact (div_le_one (by positivity)).2 (by linarith)
  have hstep : U = Z - q * ((x - 1) * U + V / k) := by
    have h := normalized_spectral_step r x y z s k hr
      (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_nonneg _) hs
    dsimp only [U, Z, V, P, Q, q] at h ⊢
    convert h using 1 <;> ring
  have hzero' : |Z - (A + B / k)| ≤ C / Δ ^ 2 := by
    simpa [Δ, mul_pow, Z, P, x, y, z, A, B, S, D, L] using hzero k r hk hr hr'
  have hdisp : |x - 1| ≤ N / Δ :=
    (rate_first_order a hk).trans (div_le_div_of_nonneg_left hN hΔ hΔk)
  have hlin : |x - 1 - a / k| ≤ E / Δ ^ 2 :=
    (rate_second_order a hk).trans
      (div_le_div_of_nonneg_left hE (by positivity) (by gcongr))
  exact spectral_transfer hΔ hΔk hq hq₁ hstep hzero' hdisp (hface k r s hk hr hr' hs)
    hlin (hside k r s hk hr hr' hs)

end D5.S3.Analytic.ShiftedXiPoisson.NymanFourthGapSpectralCorrection
