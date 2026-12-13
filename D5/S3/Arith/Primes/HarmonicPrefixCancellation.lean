/- GID: D5/S3/Arith/Primes/HarmonicPrefixCancellation
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/HarmonicPrefixCancellation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A base-p prefix detects prime-power cancellation in harmonic fractions. -/

import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Rat.Lemmas

/-! A prefix test for the common divisor in the LCM presentation of harmonic numbers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.HarmonicPrefixCancellation

section

variable {p : ℕ} [hp : Fact p.Prime]

private theorem scaled (x : ℚ) (b : ℕ) (hb : 0 < b) :
    padicNorm p ((p : ℚ)^b * x) < 1 ↔
      padicValNat p x.den < b := by
  by_cases hx : x = 0
  · subst x
    simp [hb]
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero (mul_ne_zero (pow_ne_zero b hn) hx),
    zpow_lt_one_iff_right₀ h1, padicValRat.mul (pow_ne_zero b hn) hx,
    padicValRat.pow, padicValRat.self hp.out.one_lt, padicValRat_def]
  rcases Rat.num_or_den_zero_padicVal x hp.out with h | h <;> omega

private theorem numerator (x : ℚ) :
    padicNorm p x < 1 ↔ (p : ℤ) ∣ x.num := by
  by_cases hx : x = 0
  · subst x
    simp
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hn := Rat.num_ne_zero.2 hx
  have hd := padicValInt_dvd_iff (p := p) 1 x.num
  rw [pow_one] at hd
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_lt_one_iff_right₀ h1,
    padicValRat_def, hd]
  rcases Rat.num_or_den_zero_padicVal x hp.out with h | h <;> omega

private theorem error (n b : ℕ) (hb : 0 < b) :
    padicNorm p ((p : ℚ)^b * harmonic n - harmonic (n / p^b)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, mul_add]
    by_cases h : p^b ∣ n + 1
    · have ht : (p : ℚ)^b * (↑(n / p^b + 1) : ℚ) =
          (↑(n + 1) : ℚ) := by
        exact_mod_cast (show p^b * (n / p^b + 1) = n + 1 by
          rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h])
      have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have he : (p : ℚ)^b * (↑(n + 1) : ℚ)⁻¹ =
          (↑(n / p^b + 1) : ℚ)⁻¹ := by
        rw [← ht, mul_inv_rev, mul_left_comm,
          mul_inv_cancel₀ (pow_ne_zero b hn), mul_one]
      rw [Nat.succ_div_of_dvd h, harmonic_succ (n / p^b), he,
        add_sub_add_right_eq_sub]
      exact ih
    · rw [Nat.succ_div_of_not_dvd h, add_sub_right_comm]
      refine lt_of_le_of_lt padicNorm.nonarchimedean (max_lt ih ?_)
      rw [scaled _ b hb, Rat.inv_natCast_den_of_pos (Nat.succ_pos n)]
      exact lt_of_not_ge (fun hle =>
        h ((padicValNat_dvd_iff_le (Nat.succ_ne_zero n)).2 hle))

omit hp in
theorem prefixVal (hp' : p.Prime) (n b : ℕ) (hb : 0 < b) :
    padicValNat p (harmonic n).den < b ↔
      (p : ℤ) ∣ (harmonic (n / p^b)).num := by
  let _ : Fact p.Prime := ⟨hp'⟩
  rw [← scaled _ b hb, ← numerator]
  have he := error (p := p) n b hb
  constructor
  · intro h
    have ht := lt_of_le_of_lt padicNorm.sub (max_lt h he)
    rwa [sub_sub_cancel] at ht
  · intro h
    have ht := lt_of_le_of_lt padicNorm.nonarchimedean (max_lt he h)
    rwa [sub_add_cancel] at ht

end

theorem harmonic_den_dvd_lcmUpto (n : ℕ) :
    (harmonic n).den ∣ Nat.lcmUpto n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : Nat.lcmUpto n ∣ Nat.lcmUpto (n + 1) := by
      unfold Nat.lcmUpto
      apply Finset.lcm_dvd
      intro b hb
      apply Finset.dvd_lcm
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hb).1,
          (Finset.mem_Icc.mp hb).2.trans (Nat.le_succ n)⟩
    rw [harmonic_succ]
    apply (Rat.add_den_dvd_lcm _ _).trans
    apply Nat.lcm_dvd (ih.trans hL)
    rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos n)]
    exact Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)

def commonFactor (n : ℕ) : ℕ :=
  Nat.lcmUpto n / (harmonic n).den

def G (n : ℕ) : ℕ :=
  Nat.gcd (commonFactor n * (harmonic n).num.natAbs)
    (Nat.lcmUpto n)

theorem commonFactor_mul_den (n : ℕ) :
    commonFactor n * (harmonic n).den = Nat.lcmUpto n :=
  Nat.div_mul_cancel (harmonic_den_dvd_lcmUpto n)

theorem G_eq_commonFactor (n : ℕ) :
    G n = commonFactor n := by
  unfold G
  conv_lhs =>
    arg 2
    rw [← commonFactor_mul_den n]
  rw [Nat.gcd_mul_left, (harmonic n).reduced.gcd_eq_one, mul_one]

theorem G_mul_den (n : ℕ) :
    G n * (harmonic n).den = Nat.lcmUpto n := by
  rw [G_eq_commonFactor, commonFactor_mul_den]

theorem G_ne_zero (n : ℕ) : G n ≠ 0 := by
  intro h
  apply Nat.lcmUpto_ne_zero n
  rw [← G_mul_den n, h, zero_mul]

theorem G_factorization (p n : ℕ) (hp : p.Prime) :
    (G n).factorization p + (harmonic n).den.factorization p =
      p.log n := by
  have h := congrArg (fun m : ℕ => m.factorization p)
    (G_mul_den n)
  simpa only [Nat.factorization_mul (G_ne_zero n)
    (harmonic n).den_ne_zero, Finsupp.add_apply,
    Nat.factorization_lcmUpto n hp] using h

theorem G_local_criterion (p n r : ℕ) (hp : p.Prime)
    (hr : 0 < r) :
    p ^ r ∣ G n ↔
      r ≤ p.log n ∧
      (p : ℤ) ∣
        (harmonic (n / p ^ (p.log n - r + 1))).num := by
  have hv := G_factorization p n hp
  have hd := prefixVal hp n (p.log n - r + 1) (Nat.succ_pos _)
  rw [← Nat.factorization_def _ hp] at hd
  rw [hp.pow_dvd_iff_le_factorization (G_ne_zero n), ← hd]
  omega

theorem cleared_value (n : ℕ) :
    (commonFactor n : ℚ) * (harmonic n).num = (Nat.lcmUpto n : ℚ) * harmonic n := by
  rw [← commonFactor_mul_den n, Nat.cast_mul, mul_assoc, mul_comm _ (harmonic n),
    Rat.mul_den_eq_num]

end D5.S3.Arith.Primes.HarmonicPrefixCancellation
