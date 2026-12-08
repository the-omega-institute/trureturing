/- GID: D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.claim; result=D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.result; claim=D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.claim
   digest: The odd central coprime binomial gcd conjecture fails at 10460353935. -/

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Chung, arXiv:2612.11603v1, pp. 2–3 and Conjecture 5.2 on p. 10. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FactorialRatio.ChungCentralBinomialGcdRefutation

private abbrev N : ℕ := 10460353935
private abbrev Q : ℕ := 10460353697

/-- The largest prime power at most n, with its prime and positive exponent. -/
def MaxPrimePower (n P p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ P = p ^ e ∧ P ≤ n ∧
    ∀ q f : ℕ, q.Prime → 0 < f → q ^ f ≤ n → q ^ f ≤ P

/-- The finite set of binomial coefficients in Chung's central coprime band. -/
def B1 (n P : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter fun k =>
    n - P < k ∧ k < P ∧ n.Coprime k).image (Nat.choose n)

theorem mem_B1_iff {n P a : ℕ} (hP : P ≤ n) :
    a ∈ B1 n P ↔
      ∃ k : ℕ, n - P < k ∧ k < P ∧ n.Coprime k ∧ n.choose k = a := by
  unfold B1
  constructor
  · intro ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨k, (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2.1,
      (Finset.mem_filter.mp hk).2.2.2, rfl⟩
  · rintro ⟨k, hlo, hhi, hc, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlo, hhi, hc⟩, rfl⟩

def claim : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
    ∀ P p e : ℕ, MaxPrimePower n P p e → (B1 n P).gcd id = n * p

private lemma residue_pow (a e : ℕ) :
    (a : ZMod Q) ^ e = (Nat.powMod a e Q : ZMod Q) := by
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

private theorem Q_prime : Q.Prime := by
  apply lucas_primality Q (3 : ZMod Q)
  · change ((3 : ℕ) : ZMod Q) ^ (Q - 1) = 1
    rw [residue_pow, show Nat.powMod 3 (Q - 1) Q = 1 by decide]
    rfl
  · intro q hq hd
    have hf : Q - 1 = 2 ^ 5 * 13 ^ 2 * 89 * 103 * 211 := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have h' := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst q
      change ((3 : ℕ) : ZMod Q) ^ ((Q - 1) / 2) ≠ 1
      rw [residue_pow, show Nat.powMod 3 ((Q - 1) / 2) Q = 10460353696 by decide]
      decide
    · have h' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp
          (hq.dvd_of_dvd_pow h)
      subst q
      change ((3 : ℕ) : ZMod Q) ^ ((Q - 1) / 13) ≠ 1
      rw [residue_pow, show Nat.powMod 3 ((Q - 1) / 13) Q = 9722627461 by decide]
      decide
    · have h' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)).mp h
      subst q
      change ((3 : ℕ) : ZMod Q) ^ ((Q - 1) / 89) ≠ 1
      rw [residue_pow, show Nat.powMod 3 ((Q - 1) / 89) Q = 7092046522 by decide]
      decide
    · have h' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)).mp h
      subst q
      change ((3 : ℕ) : ZMod Q) ^ ((Q - 1) / 103) ≠ 1
      rw [residue_pow, show Nat.powMod 3 ((Q - 1) / 103) Q = 8001707258 by decide]
      decide
    · have h' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)).mp h
      subst q
      change ((3 : ℕ) : ZMod Q) ^ ((Q - 1) / 211) ≠ 1
      rw [residue_pow, show Nat.powMod 3 ((Q - 1) / 211) Q = 5420709814 by decide]
      decide

private theorem N_not_prime_power : ¬ IsPrimePow N := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, e, hp, he, hpe⟩
  have hd : 3 ∣ p ^ e := hpe ▸ (by decide : 3 ∣ N)
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hd)
  subst p
  by_cases h : e = 1
  · subst e
    norm_num at hpe
  · have h9 : 3 ^ 2 ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
    have : 9 ∣ N := hpe ▸ h9
    exact (by decide : ¬ 9 ∣ N) this

private theorem N_sub_one_not_prime_power : ¬ IsPrimePow (N - 1) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, e, hp, he, hpe⟩
  have hd : 2 ∣ p ^ e := hpe ▸ (by decide : 2 ∣ N - 1)
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hd)
  subst p
  by_cases h : e < 3
  · have he' : e ≤ 2 := by omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he'
    rw [hpe] at hh
    exact (by decide : ¬ N - 1 ≤ 2 ^ 2) hh
  · have h8 : 2 ^ 3 ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
    have : 8 ∣ N - 1 := hpe ▸ h8
    exact (by decide : ¬ 8 ∣ N - 1) this

theorem max_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ P p e, MaxPrimePower n P p e := by
  classical
  let s := (Finset.range (n + 1)).filter IsPrimePow
  have h2 : 2 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact (isPrimePow_nat_iff 2).mpr ⟨2, 1, Nat.prime_two, by decide, rfl⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image s id ⟨2, h2⟩
  obtain ⟨hPn, hPP⟩ := Finset.mem_filter.mp hP
  obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff P).mp hPP
  refine ⟨P,p,e,hp,he,heq.symm, by have := Finset.mem_range.mp hPn; omega, ?_⟩
  intro q f hq hf hqf
  exact hmax (q ^ f) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), (isPrimePow_nat_iff _).mpr ⟨q,f,hq,hf,rfl⟩⟩)

private theorem max_bounds {P p e : ℕ} (h : MaxPrimePower N P p e) :
    Q ≤ P ∧ P ≤ N - 2 ∧ p ≠ 3 := by
  obtain ⟨hp, he, hPe, hPn, hmax⟩ := h
  have hQ : Q ≤ P := by
    simpa only [pow_one] using hmax Q 1 Q_prime (by decide) (by decide)
  have hPP : IsPrimePow P := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,hPe.symm⟩
  have hnotN : P ≠ N := fun heq => N_not_prime_power (heq ▸ hPP)
  have hnotN1 : P ≠ N - 1 := fun heq => N_sub_one_not_prime_power (heq ▸ hPP)
  refine ⟨hQ, by omega, ?_⟩
  intro hp3
  subst p
  by_cases he21 : e ≤ 21
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 3) he21
    rw [← hPe] at hle
    exact (by decide : ¬ Q ≤ 3 ^ 21) (hQ.trans hle)
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 3) (show 22 ≤ e by omega)
    rw [← hPe] at hle
    exact (by decide : ¬ 3 ^ 22 ≤ N) (hle.trans hPn)

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The low digit is bounded and the quotient coefficient remains nonzero mod 3. -/
private theorem lucas_step {n k : ℕ} (h : ¬ 3 ∣ n.choose k) :
    k % 3 ≤ n % 3 ∧ ¬ 3 ∣ (n / 3).choose (k / 3) := by
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 3)
  have hn : ¬ 3 ∣ (n % 3).choose (k % 3) * (n / 3).choose (k / 3) :=
    fun hd => h ((hc.dvd_iff (dvd_refl 3)).mpr hd)
  constructor
  · by_contra! hlt
    apply hn
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    exact dvd_zero 3
  · intro hd
    exact hn (dvd_mul_of_dvd_right hd _)

/-- Strip an entire trailing block of zero ternary digits using Lucas. -/
private theorem strip_zeros (a n k : ℕ) (h : ¬ 3 ∣ (3 ^ a * n).choose k) :
    ∃ t, k = 3 ^ a * t ∧ ¬ 3 ∣ n.choose t := by
  induction a generalizing k with
  | zero =>
      exact ⟨k, by simp, by simpa only [pow_zero, one_mul] using h⟩
  | succ a ih =>
      rw [pow_succ', mul_assoc] at h
      obtain ⟨hd, hq⟩ := lucas_step h
      rw [Nat.mul_mod_right] at hd
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hq
      obtain ⟨t, ht, hnt⟩ := ih (k / 3) hq
      refine ⟨t, ?_, hnt⟩
      have hk := Nat.mod_add_div k 3
      rw [show k % 3 = 0 by omega, zero_add, ht] at hk
      rw [pow_succ', mul_assoc]
      exact hk.symm

/-- Nondivisibility by 3 forces exactly the twelve possible digit tuples. -/
private theorem restricted_digits {k : ℕ} (hk : 0 < k) (h : ¬ 3 ∣ (N - 1).choose (k - 1)) :
    ∃ i j u : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ u ≤ 2 ∧ k = 1 + i * 3 ^ 21 + j * 3 ^ 6 + u := by
  obtain ⟨hu, hq⟩ := lucas_step h
  have hdiv : (N - 1) / 3 = 3 ^ 5 * (3 ^ 15 + 1) := by decide
  rw [hdiv] at hq
  obtain ⟨v, hv, hvn⟩ := strip_zeros 5 (3 ^ 15 + 1) ((k - 1) / 3) hq
  obtain ⟨hj, hq'⟩ := lucas_step hvn
  have hm : (3 ^ 15 + 1) % 3 = 1 := by decide
  have hdiv' : (3 ^ 15 + 1) / 3 = 3 ^ 14 * 1 := by decide
  rw [hm] at hj
  rw [hdiv'] at hq'
  obtain ⟨i, hi, hin⟩ := strip_zeros 14 1 (v / 3) hq'
  have hi' : i ≤ 1 := by
    by_contra! hh
    exact hin (by rw [Nat.choose_eq_zero_of_lt hh]; exact dvd_zero 3)
  refine ⟨i, v % 3, (k - 1) % 3, hi', hj, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), ?_⟩
  have hkv := Nat.mod_add_div (k - 1) 3
  have hvv := Nat.mod_add_div v 3
  rw [hv] at hkv
  rw [hi] at hvv
  norm_num only [show (3 : ℕ)^5 = 243 by decide, show (3 : ℕ)^14 = 4782969 by decide] at hkv hvv
  norm_num only [show (3 : ℕ)^21 = 10460353203 by decide, show (3 : ℕ)^6 = 729 by decide]
  omega

private theorem not_coprime_of_common_factor {n k d : ℕ}
    (hd : 1 < d) (hn : d ∣ n) (hk : d ∣ k) : ¬ n.Coprime k := by
  intro hc
  have h := Nat.dvd_gcd hn hk
  rw [hc.gcd_eq_one] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

private theorem coprime_central_choose_prev {P k : ℕ} (hP : P ≤ N - 2)
    (hlo : N - P < k) (hhi : k < P) (hc : N.Coprime k) :
    3 ∣ (N - 1).choose (k - 1) := by
  by_contra hn
  obtain ⟨i,j,u,hi,hj,hu,hk⟩ := restricted_digits (by omega) hn
  change P ≤ 10460353933 at hP
  change 10460353935 - P < k at hlo
  interval_cases i <;> interval_cases j <;> interval_cases u <;>
    norm_num at hk <;> subst k <;> first
      | omega
      | exact not_coprime_of_common_factor (d := 3) (by decide) (by decide) (by decide) hc
      | exact not_coprime_of_common_factor (d := 5) (by decide) (by decide) (by decide) hc
      | exact not_coprime_of_common_factor (d := 43) (by decide) (by decide) (by decide) hc

private theorem nine_dvd_central_choose {P k : ℕ} (hP : P ≤ N - 2)
    (hlo : N - P < k) (hhi : k < P) (hc : N.Coprime k) :
    9 ∣ N.choose k := by
  have h3 := coprime_central_choose_prev hP hlo hhi hc
  have hN : 3 ∣ N := by decide
  have hd : 9 ∣ N * (N - 1).choose (k - 1) := by
    exact Nat.mul_dvd_mul hN h3
  have hident := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
  have hk : k - 1 + 1 = k := by omega
  rw [show N - 1 + 1 = N by decide, hk] at hident
  rw [hident] at hd
  have hk3 : Nat.Coprime 3 k := hc.of_dvd_left hN
  exact (hk3.pow_left 2).dvd_of_dvd_mul_right hd

private theorem nine_dvd_central_gcd {P p e : ℕ} (h : MaxPrimePower N P p e) :
    9 ∣ (B1 N P).gcd id := by
  have hP := (max_bounds h).2.1
  apply Finset.dvd_gcd_iff.mpr
  intro a ha
  obtain ⟨k,hlo,hhi,hc,rfl⟩ := (mem_B1_iff h.2.2.2.1).mp ha
  exact nine_dvd_central_choose hP hlo hhi hc

private theorem nine_not_dvd_np {P p e : ℕ} (h : MaxPrimePower N P p e) :
    ¬ 9 ∣ N * p := by
  have hp3 := (max_bounds h).2.2
  intro hd
  have hc : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hdiv => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp hdiv).symm)
  exact (by decide : ¬ 9 ∣ N) ((hc.pow_left 2).dvd_of_dvd_mul_right hd)

private theorem counterexample_for_every_max {P p e : ℕ} (h : MaxPrimePower N P p e) :
    (B1 N P).gcd id ≠ N * p := by
  intro heq
  exact nine_not_dvd_np h (heq ▸ nine_dvd_central_gcd h)

theorem result : ¬ claim := by
  intro conjecture
  obtain ⟨P,p,e,hmax⟩ := max_exists N (by decide)
  have hodd : Odd N := ⟨5230176967, by decide⟩
  exact counterexample_for_every_max hmax
    (conjecture N (by decide) hodd N_not_prime_power P p e hmax)

end D5.S3.Arith.FactorialRatio.ChungCentralBinomialGcdRefutation
