/- GID: D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude
   generality: G
   mirror-B: D5/B/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude
   mirror-E: Reg/D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude
   anchors: []
   utility: none
   digest: Infinitely many even central coprime binomial gcd exceptions outside the family 2^s+2. -/

import D5.S3.Arith.FactorialRatio.ChungCentralBinomialGcdRefutation

/-!
The infinitude question in Chung, arXiv:2612.11603v1, §5, p. 11.
The maximum prime power and central coprime band are defined on pp. 2–3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude

open D5.S3.Arith.FactorialRatio.ChungCentralBinomialGcdRefutation (MaxPrimePower B1 mem_B1_iff max_exists)

private instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The low digit is bounded and the quotient coefficient remains nonzero mod 2. -/
private theorem lucas_step {n k : ℕ} (h : ¬ 2 ∣ n.choose k) :
    k % 2 ≤ n % 2 ∧ ¬ 2 ∣ (n / 2).choose (k / 2) := by
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)
  have hn : ¬ 2 ∣ (n % 2).choose (k % 2) * (n / 2).choose (k / 2) :=
    fun hd => h ((hc.dvd_iff (dvd_refl 2)).mpr hd)
  constructor
  · by_contra! hlt
    apply hn
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    exact dvd_zero 2
  · intro hd
    exact hn (dvd_mul_of_dvd_right hd _)

/-- Strip an entire trailing block of zero binary digits using Lucas. -/
private theorem strip_binary_zeros (a n k : ℕ) (h : ¬ 2 ∣ (2 ^ a * n).choose k) :
    ∃ t, k = 2 ^ a * t ∧ ¬ 2 ∣ n.choose t := by
  induction a generalizing k with
  | zero =>
      exact ⟨k, by simp, by simpa only [pow_zero, one_mul] using h⟩
  | succ a ih =>
      rw [pow_succ', mul_assoc] at h
      obtain ⟨hd, hq⟩ := lucas_step h
      rw [Nat.mul_mod_right] at hd
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hq
      obtain ⟨t, ht, hnt⟩ := ih (k / 2) hq
      refine ⟨t, ?_, hnt⟩
      have hk := Nat.mod_add_div k 2
      rw [show k % 2 = 0 by omega, zero_add, ht] at hk
      rw [pow_succ', mul_assoc]
      exact hk.symm

/-- A sparse predecessor row permits only four odd indices with an odd coefficient. -/
private theorem restricted_binary_indices {a k : ℕ} (ha : 0 < a) (hk : k % 2 = 1)
    (h : ¬ 2 ∣ (5 * 2 ^ a + 1).choose (k - 1)) :
    k = 1 ∨ k = 2 ^ a + 1 ∨ k = 4 * 2 ^ a + 1 ∨ k = 5 * 2 ^ a + 1 := by
  have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  obtain ⟨_, hq⟩ := lucas_step h
  have hdiv : (5 * 2 ^ a + 1) / 2 = 2 ^ (a - 1) * 5 := by
    rw [hpow]
    omega
  rw [hdiv] at hq
  obtain ⟨u, hu, h5⟩ := strip_binary_zeros (a - 1) 5 ((k - 1) / 2) hq
  obtain ⟨_, hq5⟩ := lucas_step h5
  have h2 : ¬ 2 ∣ (2 ^ 1 * 1).choose (u / 2) := hq5
  obtain ⟨v, hv, h1⟩ := strip_binary_zeros 1 1 (u / 2) h2
  have hvle : v ≤ 1 := by
    by_contra! hlt
    exact h1 (Nat.choose_eq_zero_of_lt hlt ▸ dvd_zero 2)
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5 := by
    have hu_decomp := Nat.mod_add_div u 2
    rw [hv] at hu_decomp
    norm_num at hu_decomp
    omega
  have hk_eq : k = 2 ^ a * u + 1 := by
    have hk_decomp := Nat.mod_add_div (k - 1) 2
    have hrem : (k - 1) % 2 = 0 := by omega
    rw [hrem, zero_add, hu, ← Nat.mul_assoc, ← hpow] at hk_decomp
    omega
  rcases hu_cases with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa only [mul_zero, zero_add] using hk_eq)
  · exact Or.inr (Or.inl (by simpa only [mul_one] using hk_eq))
  · exact Or.inr (Or.inr (Or.inl (by rwa [Nat.mul_comm (2 ^ a)] at hk_eq)))
  · exact Or.inr (Or.inr (Or.inr (by rwa [Nat.mul_comm (2 ^ a)] at hk_eq)))

/-- Four steps of the crossing multiply the ratio by more than two. -/
private theorem crossing_exists (t : ℕ) : ∃ j : ℕ, 2 ^ (t + 14 * j) < 3 ^ (9 * j) := by
  have hseed : 2 * (2 ^ 14 : ℕ) ^ 4 < (3 ^ 9 : ℕ) ^ 4 := by
    rw [← pow_mul, ← pow_mul]
    norm_num
  have hgrowth := Nat.pow_le_pow_left hseed.le (t + 1)
  refine ⟨4 * (t + 1), ?_⟩
  rw [pow_add, pow_mul, pow_mul 3 9]
  have hstep : (2 : ℕ) ^ t < 2 ^ (t + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
  apply (Nat.mul_lt_mul_of_pos_right hstep (by positivity)).trans_le
  simpa only [mul_pow, pow_mul] using hgrowth

/-- At the first crossing, the factor above the power of two is less than (5/4). -/
private theorem first_crossing (t : ℕ) :
    ∃ j : ℕ, 0 < j ∧ 2 ^ (t + 14 * j) < 3 ^ (9 * j) ∧
      4 * 3 ^ (9 * j) < 5 * 2 ^ (t + 14 * j) ∧
      (∀ i < j, 3 ^ (9 * i) ≤ 2 ^ (t + 14 * i)) := by
  let j := Nat.find (crossing_exists t)
  have hj : 2 ^ (t + 14 * j) < 3 ^ (9 * j) := Nat.find_spec (crossing_exists t)
  have hj_pos : 0 < j := by
    by_contra! h
    have hj_zero : j = 0 := by omega
    rw [hj_zero] at hj
    simp at hj
  have hleast (i : ℕ) (hi : i < j) : 3 ^ (9 * i) ≤ 2 ^ (t + 14 * i) :=
    Nat.le_of_not_gt (Nat.find_min (crossing_exists t) hi)
  have hprev := hleast (j - 1) (by omega)
  have hbound : 3 ^ (9 * j) ≤ 3 ^ 9 * 2 ^ (t + 14 * (j - 1)) := by
    rw [show 9 * j = 9 + 9 * (j - 1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ hprev
  refine ⟨j, hj_pos, hj, ?_, hleast⟩
  calc
    4 * 3 ^ (9 * j) ≤ 4 * (3 ^ 9 * 2 ^ (t + 14 * (j - 1))) :=
      Nat.mul_le_mul_left _ hbound
    _ = (4 * 3 ^ 9) * 2 ^ (t + 14 * (j - 1)) := (Nat.mul_assoc _ _ _).symm
    _ < (5 * 2 ^ 14) * 2 ^ (t + 14 * (j - 1)) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 5 * 2 ^ (t + 14 * j) := by
      rw [Nat.mul_assoc, ← pow_add]
      congr 2
      omega

/-- The exponents of the rows admitting a prime-power crossing are unbounded. -/
private theorem unbounded_crossing_exponents (T : ℕ) :
    ∃ r j : ℕ, T ≤ r ∧ 5 ≤ r ∧ Odd r ∧ 0 < j ∧
      2 ^ r < 3 ^ (9 * j) ∧ 3 ^ (9 * j) < 5 * 2 ^ (r - 2) + 2 := by
  let t := 2 * T + 5
  obtain ⟨j, hj, hlow, hupp, _⟩ := first_crossing t
  let r := t + 14 * j
  have hTr : T ≤ r := by dsimp [r, t]; omega
  have hr : 5 ≤ r := by dsimp [r, t]; omega
  have hodd : Odd r := by rw [Nat.odd_iff]; dsimp [r, t]; omega
  have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
    rw (occs := .pos [1]) [show r = 2 + (r - 2) by omega, pow_add]
    rfl
  change 4 * 3 ^ (9 * j) < 5 * 2 ^ r at hupp
  rw [hpow] at hupp
  exact ⟨r, j, hTr, hr, hodd, hj, hlow, by omega⟩

/-- The even family, parameterized by the lower of the two nonzero digits of n - 2. -/
private def row (a : ℕ) : ℕ := 5 * 2 ^ a + 2

private theorem row_mod_four {a : ℕ} (ha : 2 ≤ a) : row a % 4 = 2 := by
  have hd : 4 ∣ (2 : ℕ) ^ a := Nat.pow_dvd_pow 2 ha
  obtain ⟨c, hc⟩ := hd
  unfold row
  rw [hc]
  omega

private theorem row_gt_two (a : ℕ) : 2 < row a := by
  have hc : 0 < (2 : ℕ) ^ a := by positivity
  unfold row
  omega

private theorem row_even {a : ℕ} (ha : 2 ≤ a) : Even (row a) := by
  rw [Nat.even_iff]
  have := row_mod_four ha
  omega

private theorem row_not_prime_power {a : ℕ} (ha : 2 ≤ a) : ¬ IsPrimePow (row a) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, e, hp, he, heq⟩
  have hmod := row_mod_four ha
  have h2n : 2 ∣ row a := Nat.dvd_of_mod_eq_zero (by omega)
  have h2p := Nat.prime_two.dvd_of_dvd_pow (heq.symm ▸ h2n)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  subst p
  by_cases h : e = 1
  · have hgt := row_gt_two a
    simp only [h, pow_one] at heq
    omega
  · have h4n : 4 ∣ row a := heq ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ e)
    have := Nat.mod_eq_zero_of_dvd h4n
    omega

private theorem row_not_two_pow_add_two (a s : ℕ) : row a ≠ 2 ^ s + 2 := by
  intro h
  have heq : 5 * 2 ^ a = 2 ^ s := by unfold row at h; omega
  have hd : 5 ∣ (2 : ℕ) ^ s := ⟨2 ^ a, heq.symm⟩
  have hp5 : Nat.Prime 5 := by decide
  have habs := (Nat.prime_dvd_prime_iff_eq hp5 Nat.prime_two).mp (hp5.dvd_of_dvd_pow hd)
  omega

private theorem two_pow_mod_three_of_odd {a : ℕ} (ha : Odd a) : 2 ^ a % 3 = 2 := by
  obtain ⟨d, rfl⟩ := ha
  have hsq : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  have hmod := (hsq.pow d).mul (Nat.ModEq.refl (n := 3) 2)
  change (2 ^ 2) ^ d * 2 % 3 = 1 ^ d * 2 % 3 at hmod
  simpa only [pow_add, pow_mul, pow_one, one_pow, one_mul, show 2 % 3 = 2 by decide] using hmod

private theorem not_coprime_of_common_factor {n k d : ℕ}
    (hd : 1 < d) (hn : d ∣ n) (hk : d ∣ k) : ¬ n.Coprime k := by
  intro hc
  have h := Nat.dvd_gcd hn hk
  rw [hc.gcd_eq_one] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

/-- The candidate exclusions force an extra factor of two in the predecessor row. -/
private theorem two_dvd_central_choose_prev {a P k : ℕ} (ha : 2 ≤ a) (ha_odd : Odd a)
    (hP : P < row a) (hlo : row a - P < k) (hhi : k < P)
    (hc : (row a).Coprime k) : 2 ∣ (row a - 1).choose (k - 1) := by
  have hC := two_pow_mod_three_of_odd ha_odd
  have hEven := row_mod_four ha
  have hk : k % 2 = 1 := by
    by_contra! h
    have h2n : 2 ∣ row a := Nat.dvd_of_mod_eq_zero (by omega)
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    exact not_coprime_of_common_factor (by decide) h2n h2k hc
  have h3n : 3 ∣ row a := Nat.dvd_of_mod_eq_zero (by unfold row; omega)
  have hprev : row a - 1 = 5 * 2 ^ a + 1 := by unfold row; omega
  by_contra hn
  rw [hprev] at hn
  rcases restricted_binary_indices (by omega : 0 < a) hk hn with h | h | h | h
  · omega
  · have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    exact not_coprime_of_common_factor (by decide) h3n h3k hc
  · have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    exact not_coprime_of_common_factor (by decide) h3n h3k hc
  · omega

private theorem four_dvd_central_choose {a P k : ℕ} (ha : 2 ≤ a) (ha_odd : Odd a)
    (hP : P < row a) (hlo : row a - P < k) (hhi : k < P)
    (hc : (row a).Coprime k) : 4 ∣ (row a).choose k := by
  have h2prev := two_dvd_central_choose_prev ha ha_odd hP hlo hhi hc
  have hmod := row_mod_four ha
  have h2n : 2 ∣ row a := Nat.dvd_of_mod_eq_zero (by omega)
  have hdiv : 4 ∣ row a * (row a - 1).choose (k - 1) := Nat.mul_dvd_mul h2n h2prev
  have hident := Nat.add_one_mul_choose_eq (row a - 1) (k - 1)
  rw [show row a - 1 + 1 = row a by omega, show k - 1 + 1 = k by omega] at hident
  rw [hident] at hdiv
  exact ((hc.of_dvd_left h2n).pow_left 2).dvd_of_dvd_mul_right hdiv

/-- One prime power strictly above 2^(a+2) gives the required bounds for every maximum. -/
private theorem max_bounds {a j P p e : ℕ} (ha : 2 ≤ a) (hj : 0 < j)
    (hlo : 2 ^ (a + 2) < 3 ^ (9 * j)) (hhi : 3 ^ (9 * j) < row a)
    (h : MaxPrimePower (row a) P p e) :
    2 ^ (a + 2) < P ∧ P < row a ∧ Odd p ∧ 1 ≤ row a - P ∧ row a - P < 2 ^ a + 2 := by
  obtain ⟨hp, he, hPe, hPn, hmax⟩ := h
  have hPow : 3 ^ (9 * j) ≤ P := hmax 3 (9 * j) Nat.prime_three (by omega) hhi.le
  have hPlow := hlo.trans_le hPow
  have hPstrict : P < row a := by
    refine lt_of_le_of_ne hPn ?_
    intro hEq
    exact row_not_prime_power ha ((isPrimePow_nat_iff _).mpr ⟨p, e, hp, he, hPe.symm.trans hEq⟩)
  have hpow2 : (2 : ℕ) ^ (a + 2) = 4 * 2 ^ a := by rw [Nat.add_comm a, pow_add]; rfl
  have hc : 4 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hn_upper : row a < 2 ^ (a + 2 + 1) := by
    rw [pow_succ, hpow2]
    unfold row
    omega
  have hp2 : p ≠ 2 := by
    intro heq
    rw [heq] at hPe
    have he_gt : a + 2 < e := by
      by_contra! hle
      have hback := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      rw [← hPe] at hback
      omega
    have hforward := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 2 + 1 ≤ e by omega)
    rw [← hPe] at hforward
    omega
  refine ⟨hPlow, hPstrict, hp.odd_of_ne_two hp2, by omega, ?_⟩
  rw [hpow2] at hPlow
  unfold row
  unfold row at hPstrict
  omega

private theorem four_not_dvd_row_mul {a p : ℕ} (ha : 2 ≤ a) (hp : Odd p) : ¬ 4 ∣ row a * p := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, row_mod_four ha]
  have hodd := Nat.odd_iff.mp hp
  omega

/-- The index (2C+1) is in the band, with a Bézout identity for its coprimality. -/
private theorem central_coprime_witness {a P : ℕ} (ha : 2 ≤ a)
    (hlo : 4 * 2 ^ a < P) (hb : row a - P < 2 ^ a + 2) :
    let k := 2 * 2 ^ a + 1
    row a - P < k ∧ k < P ∧ (row a).Coprime k ∧ 5 * k - 2 * row a = 1 := by
  dsimp only
  let k := 2 * 2 ^ a + 1
  change row a - P < k ∧ k < P ∧ (row a).Coprime k ∧ 5 * k - 2 * row a = 1
  have hC : 4 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hidentity : 5 * k - 2 * row a = 1 := by dsimp [k, row]; omega
  have hcoprime : (row a).Coprime k := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one, ← hidentity]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have hklo : row a - P < k := by dsimp [k]; omega
  have hkhi : k < P := by dsimp [k]; omega
  exact ⟨hklo, hkhi, hcoprime, hidentity⟩

private theorem B1_nonempty_of_bounds {a P : ℕ} (ha : 2 ≤ a) (hP : P ≤ row a)
    (hlo : 4 * 2 ^ a < P) (hb : row a - P < 2 ^ a + 2) : (B1 (row a) P).Nonempty := by
  obtain ⟨hklo, hkhi, hcoprime, _⟩ := central_coprime_witness ha hlo hb
  exact ⟨_, (mem_B1_iff hP).mpr ⟨2 * 2 ^ a + 1, hklo, hkhi, hcoprime, rfl⟩⟩

private theorem four_dvd_central_gcd {a P : ℕ} (ha : 2 ≤ a) (ha_odd : Odd a)
    (hP : P < row a) : 4 ∣ (B1 (row a) P).gcd id := by
  apply Finset.dvd_gcd_iff.mpr
  intro c hc
  obtain ⟨k, hlo, hhi, hcoprime, rfl⟩ := (mem_B1_iff hP.le).mp hc
  exact four_dvd_central_choose ha ha_odd hP hlo hhi hcoprime

/-- For any maximum prime-power witness, the two sides differ at the prime two. -/
private theorem row_exception {a j P p e : ℕ} (ha : 2 ≤ a) (ha_odd : Odd a) (hj : 0 < j)
    (hlo : 2 ^ (a + 2) < 3 ^ (9 * j)) (hhi : 3 ^ (9 * j) < row a)
    (h : MaxPrimePower (row a) P p e) :
    (B1 (row a) P).Nonempty ∧ 4 ∣ (B1 (row a) P).gcd id ∧
      ¬ 4 ∣ row a * p ∧ (B1 (row a) P).gcd id ≠ row a * p := by
  obtain ⟨hPlow, hP, hp, _, hb⟩ := max_bounds ha hj hlo hhi h
  rw [pow_add (2 : ℕ) a 2, Nat.mul_comm] at hPlow
  have hdvd := four_dvd_central_gcd ha ha_odd hP
  have hndvd := four_not_dvd_row_mul ha hp
  exact ⟨B1_nonempty_of_bounds ha hP.le hPlow hb, hdvd, hndvd, fun heq => hndvd (heq ▸ hdvd)⟩

/-- For every cutoff there is a strictly larger even exception outside (2^s+2). -/
private theorem arbitrarily_large_even_exceptions (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧
      (∀ s : ℕ, n ≠ 2 ^ s + 2) ∧ (∃ P p e, MaxPrimePower n P p e) ∧
      ∀ P p e : ℕ, MaxPrimePower n P p e →
        (B1 n P).Nonempty ∧ (B1 n P).gcd id ≠ n * p := by
  obtain ⟨r, j, hrM, hr, hr_odd, hj, hlo, hhi⟩ := unbounded_crossing_exponents (M + 2)
  let a := r - 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have ha_odd : Odd a := by
    rw [Nat.odd_iff] at hr_odd ⊢
    dsimp [a]
    omega
  have hM : M < row a := by
    have hPow : a < 2 ^ a := Nat.lt_two_pow_self
    unfold row
    dsimp [a] at *
    omega
  have hgt := row_gt_two a
  refine ⟨row a, hM, hgt, row_even ha, row_not_prime_power ha, row_not_two_pow_add_two a,
    max_exists _ (by omega), ?_⟩
  intro P p e h
  have heq : a + 2 = r := by dsimp [a]; omega
  obtain ⟨hne, _, _, hneq⟩ := row_exception ha ha_odd hj (heq.symm ▸ hlo) hhi h
  exact ⟨hne, hneq⟩

/-- The infinitude clause of Chung's Problem in §5. -/
theorem result :
    {n : ℕ | 2 ≤ n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ s : ℕ, n ≠ 2 ^ s + 2) ∧
      ∀ P p e : ℕ, MaxPrimePower n P p e → (B1 n P).gcd id ≠ n * p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n, hM, hn, heven, hnp, hform, _, h⟩ := arbitrarily_large_even_exceptions M
  exact ⟨n, ⟨by omega, heven, hnp, hform, fun P p e hmax => (h P p e hmax).2⟩, hM⟩

end D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude
