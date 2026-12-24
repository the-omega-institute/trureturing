/- GID: D5/S3/Factorization/PowerTwoDifferenceSquare
   generality: G
   mirror-B: D5/B/S3/Factorization/PowerTwoDifferenceSquare
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: []
   utility: none
   digest: Square values of like-power differences of a power of two and its predecessor. -/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
For `d ≥ 1`, the difference `(2 ^ d) ^ L - (2 ^ d - 1) ^ L` is a perfect square exactly when
`L ≤ 1` or `d = L = 3`.

Write `D = 2 ^ d - 1`. For odd `L = 2 * k + 1` a square value gives an odd solution
`(x, D ^ k)` of `x ^ 2 + D * y ^ 2 = 2 ^ (d * L)`. Multiplication by the conjugate of
`1 + √(-D)` and division by `2 ^ (d - 1)` lowers the exponent by `d - 2`, so every odd solution is,
up to sign and conjugation, a power of `1 + √(-D)` divided by a power of two. If no prime factor
of `D` is below five, the binomial expansion of the `t`-th power shows that `D ^ k` divides its
imaginary part only if it divides `t`; this is incompatible with the size of `t` unless
`d = L = 3`. For even `d` the prime three divides `D`, and a coprime factorization is used instead.
-/

set_option autoImplicit false

namespace D5.S3.Factorization.PowerTwoDifferenceSquare

/-- An odd solution of `x ^ 2 + (2 ^ d - 1) * y ^ 2 = 2 ^ N`, normalized by `x ≡ y (mod 4)`, is up
to sign a power of `1 + √(-(2 ^ d - 1))` divided by a power of two, and the exponent determines
`N`. -/
private theorem odd_solution_eq_pow {d : ℕ} (hd : 3 ≤ d) (N : ℕ) :
    ∀ x y : ℤ, Odd y → 4 ∣ x - y → x ^ 2 + (2 ^ d - 1) * y ^ 2 = 2 ^ N →
      ∃ s : ℕ, N = d + s * (d - 2) ∧
        ((2 : ℤ√(-(2 ^ d - 1))) ^ s * ⟨x, y⟩ = ⟨1, 1⟩ ^ (s + 1) ∨
          (2 : ℤ√(-(2 ^ d - 1))) ^ s * ⟨x, y⟩ = -⟨1, 1⟩ ^ (s + 1)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x y hy hxy h
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  have hD : (8 : ℤ) ≤ 2 ^ (e + 3) := by
    rw [pow_add]; have : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    linarith
  have hy1 : 1 ≤ y ^ 2 := by
    have : y ≠ 0 := by rintro rfl; simp at hy
    have := sq_pos_of_ne_zero this
    omega
  have hx : Odd x := by
    obtain ⟨a, rfl⟩ := hy; obtain ⟨b, hb⟩ := hxy
    exact ⟨2 * b + a, by omega⟩
  have hx1 : 1 ≤ x ^ 2 := by
    have : x ≠ 0 := by rintro rfl; simp at hx
    have := sq_pos_of_ne_zero this
    omega
  have hN : e + 3 ≤ N := by
    have : (2 : ℤ) ^ (e + 3) ≤ 2 ^ N := by nlinarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 this
  rcases hN.eq_or_lt with rfl | hlt
  · have hy2 : y ^ 2 = 1 := by nlinarith
    have hx2 : x ^ 2 = 1 := by rw [hy2] at h; linarith
    refine ⟨0, by simp, ?_⟩
    rcases sq_eq_one_iff.1 hy2 with rfl | rfl <;>
      rcases sq_eq_one_iff.1 hx2 with rfl | rfl <;>
      first | (exfalso; revert hxy; decide) | simp [Zsqrtd.ext_iff]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + (e + 4) := ⟨N - (e + 4), by omega⟩
    -- the difference `x - y` is divisible by `2 ^ (d - 1)` with odd quotient
    obtain ⟨c, hc⟩ := hxy
    obtain ⟨a, ha⟩ := hy
    have hprod : c * (y + 2 * c) = 2 ^ e * (2 ^ (M + 1) - y ^ 2) := by
      have : x = y + 4 * c := by linarith
      subst this
      have h' : (8 : ℤ) * (c * (y + 2 * c)) = 8 * (2 ^ e * (2 ^ (M + 1) - y ^ 2)) := by
        have h1 : (2 : ℤ) ^ (M + (e + 4)) = 8 * 2 ^ e * 2 ^ (M + 1) := by ring
        have h2 : (2 : ℤ) ^ (e + 3) = 8 * 2 ^ e := by ring
        rw [h1, h2] at h
        linear_combination h
      exact mul_left_cancel₀ (by norm_num) h'
    have hcop : IsCoprime ((2 : ℤ) ^ e) (y + 2 * c) :=
      IsCoprime.pow_left ⟨-(a + c), 1, by rw [ha]; ring⟩
    obtain ⟨q, hq⟩ : (2 : ℤ) ^ e ∣ c := hcop.dvd_of_dvd_mul_right ⟨_, hprod⟩
    have h2e : (2 : ℤ) ^ e ≠ 0 := by positivity
    have hq' : q * (y + 2 * c) = 2 ^ (M + 1) - y ^ 2 := by
      apply mul_left_cancel₀ h2e
      rw [← hprod, hq]; ring
    have hqo : Odd q := by
      by_contra hne
      rw [Int.not_odd_iff_even] at hne
      obtain ⟨r, hr⟩ := hne
      have hy' : Odd (y ^ 2) := Odd.pow ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hy'
      rw [hr, hb, pow_succ] at hq'
      have : (2 : ℤ) * (r * (y + 2 * c) - 2 ^ M + b) = -1 := by linear_combination hq'
      omega
    -- the descended pair is `(q + 2 * y, -q)`
    have hx' : x = y + 2 ^ (e + 2) * q := by
      rw [pow_add]; linear_combination hc + 4 * hq
    have hnorm : (q + 2 * y) ^ 2 + (2 ^ (e + 3) - 1) * (-q) ^ 2 = 2 ^ (M + 3) := by
      have : (2 : ℤ) ^ (M + 3) = 4 * 2 ^ (M + 1) := by ring
      rw [this, show (2 : ℤ) ^ (M + 1) = q * (y + 2 * c) + y ^ 2 by linear_combination -hq', hq]
      ring
    obtain ⟨r, hr⟩ := hqo
    obtain ⟨s, hs, hpow⟩ := ih (M + 3) (by omega) (q + 2 * y) (-q)
      ⟨-r - 1, by rw [hr]; ring⟩ ⟨r + a + 1, by rw [hr, ha]; ring⟩ hnorm
    refine ⟨s + 1, ?_, ?_⟩
    · have : (s + 1) * (e + 3 - 2) = s * (e + 3 - 2) + (e + 1) := by
        rw [Nat.add_mul]; omega
      omega
    · have hstep : (2 : ℤ√(-(2 ^ (e + 3) - 1))) * ⟨x, y⟩ = ⟨q + 2 * y, -q⟩ * ⟨1, 1⟩ := by
        rw [hx']
        ext
        · simp [Zsqrtd.re_mul]; ring
        · simp [Zsqrtd.im_mul]
      rw [pow_succ 2 s, mul_assoc, hstep, ← mul_assoc]
      rcases hpow with hpow | hpow
      · left; rw [hpow, ← pow_succ]
      · right; rw [hpow, neg_mul, ← pow_succ]

/-- The powers of `√(-D)`: the imaginary part of the `m`-th power vanishes for even `m` and is
`(-D) ^ i` for `m = 2 * i + 1`. -/
private theorem im_sqrtd_pow (D : ℤ) (i : ℕ) :
    ((⟨0, 1⟩ : ℤ√D) ^ (2 * i)) = ⟨D ^ i, 0⟩ ∧ ((⟨0, 1⟩ : ℤ√D) ^ (2 * i + 1)) = ⟨0, D ^ i⟩ := by
  have h : ((⟨0, 1⟩ : ℤ√D) ^ (2 * i)) = ⟨D ^ i, 0⟩ := by
    induction i with
    | zero => simp [Zsqrtd.ext_iff]
    | succ i ih =>
      rw [mul_add, pow_add, ih]
      ext <;> simp [pow_succ]
  refine ⟨h, ?_⟩
  rw [pow_succ, h]
  ext <;> simp

/-- For a prime `p ≥ 5` dividing `D` and a power `p ^ a` dividing `t`, each binomial term of index
`2 * i + 1 ≥ 3` is divisible by `p ^ (a + 1)`. -/
private theorem prime_pow_dvd_choose_mul_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {D a t i : ℕ}
    (hpD : p ∣ D) (ht : p ^ a ∣ t) (hi : 1 ≤ i) :
    p ^ (a + 1) ∣ t.choose (2 * i + 1) * D ^ i := by
  rcases t with _ | t
  · simp
  obtain ⟨e, r, hr, her⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := 2 * i + 1) (by omega) p hp.ne_one
  have hbound : 2 * i + 1 < 5 ^ i := by
    clear her
    induction i, hi using Nat.le_induction with
    | base => norm_num
    | succ i _ ih => rw [pow_succ]; omega
  have hei : e < i := by
    have h1 : p ^ e ≤ 2 * i + 1 := by
      rw [her]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hr (h ▸ dvd_zero _))
    have h2 : p ^ e < p ^ i := h1.trans_lt (hbound.trans_le (Nat.pow_le_pow_left hp5 i))
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 h2
  have hC : p ^ a ∣ p ^ e * (t + 1).choose (2 * i + 1) := by
    have h1 : p ^ a ∣ r * (p ^ e * (t + 1).choose (2 * i + 1)) := by
      have := Nat.add_one_mul_choose_eq t (2 * i)
      rw [show r * (p ^ e * (t + 1).choose (2 * i + 1)) = (t + 1) * t.choose (2 * i) by
        rw [this, her]; ring]
      exact ht.mul_right _
    exact (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)).dvd_of_dvd_mul_left h1
  have hmul : p ^ e * p ^ (a + 1) ∣ p ^ e * ((t + 1).choose (2 * i + 1) * D ^ i) := by
    have h1 := mul_dvd_mul hC (pow_dvd_pow_of_dvd hpD i)
    rw [mul_assoc, ← pow_add] at h1
    rw [← pow_add]
    exact (pow_dvd_pow p (by omega)).trans h1
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) hmul

/-- The imaginary part of `(1 + √(-D)) ^ t` is congruent to `t` to one more power of `p` than the
one known to divide `t`. -/
private theorem im_pow_sub_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {D a t : ℕ}
    (hpD : p ∣ D) (ht : p ^ a ∣ t) :
    ((p : ℤ) ^ (a + 1)) ∣ ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ t).im - t := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  have hsum : ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ t).im =
      ∑ m ∈ Finset.range (t + 1), ((⟨0, 1⟩ : ℤ√(-(D : ℤ))) ^ m).im * (t.choose m : ℤ) := by
    have h1 : (⟨1, 1⟩ : ℤ√(-(D : ℤ))) = ⟨0, 1⟩ + 1 := by ext <;> simp
    rw [h1, add_pow]
    have h2 : ∀ (s : Finset ℕ) (f : ℕ → ℤ√(-(D : ℤ))), (∑ m ∈ s, f m).im = ∑ m ∈ s, (f m).im := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Zsqrtd.im_add, ih]
    rw [h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Zsqrtd.im_mul]
  have hone : (t : ℤ) = ∑ m ∈ Finset.range (t + 1), if m = 1 then (t : ℤ) else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (by simp; omega)]
  rw [hsum, hone, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [(im_sqrtd_pow _ i).1, ite_eq_right (by omega)]; simp
  · rw [(im_sqrtd_pow _ i).2]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [ite_eq_right (by omega), sub_zero, neg_pow, mul_assoc]
      refine Dvd.dvd.mul_left ?_ _
      have := prime_pow_dvd_choose_mul_pow hp hp5 hpD ht hi
      rw [mul_comm]
      exact_mod_cast this

/-- If all prime factors of `D` are at least five, a power of `D` dividing the imaginary part of
`(1 + √(-D)) ^ t` divides `t`. -/
private theorem pow_dvd_index {D k t : ℕ} (hD : ∀ p : ℕ, p.Prime → p ∣ D → 5 ≤ p)
    (h : ((D : ℤ) ^ k) ∣ ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ t).im) : D ^ k ∣ t := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hpm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hpD : p ∣ D := hp.dvd_of_dvd_pow ((dvd_pow_self p hm.ne').trans hpm)
  have hdvd : ((p : ℤ) ^ m) ∣ ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ t).im :=
    (by exact_mod_cast hpm : ((p : ℤ) ^ m) ∣ (D : ℤ) ^ k).trans h
  clear hpm hm
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := im_pow_sub_dvd hp (hD p hp hpD) hpD (ih ((pow_dvd_pow _ (Nat.le_succ m)).trans hdvd))
    have h2 := (dvd_sub_right hdvd).1 h1
    exact_mod_cast h2

/-- No square value for even `d ≥ 2` and odd `L ≥ 3`. -/
private theorem even_case {h L : ℕ} (hh : 1 ≤ h) (hL : Odd L) (hL3 : 3 ≤ L) (m : ℤ) (hm : 0 ≤ m) :
    (2 ^ (2 * h) : ℤ) ^ L - (2 ^ (2 * h) - 1) ^ L ≠ m ^ 2 := by
  intro heq
  set D : ℤ := 2 ^ (2 * h) - 1 with hDdef
  have hD3 : 3 ≤ D := by
    have : (2 : ℤ) ^ 2 ≤ 2 ^ (2 * h) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hDodd : Odd D := ⟨2 ^ (2 * h - 1) - 1, by
    rw [hDdef, ← Nat.sub_add_cancel (show 1 ≤ 2 * h by omega), pow_succ]
    simp only [Nat.add_sub_cancel]; ring⟩
  set A : ℤ := 2 ^ (h * L) with hA
  have hfac : (A - m) * (A + m) = D ^ L := by
    have : (2 ^ (2 * h) : ℤ) ^ L = A ^ 2 := by rw [hA]; ring
    rw [this] at heq; linear_combination heq
  have hDL : 0 < D ^ L := by positivity
  have hApos : 0 < A := by positivity
  have hodd : Odd ((A - m) * (A + m)) := hfac ▸ hDodd.pow
  have hodd' := Int.odd_mul.1 hodd
  have hcop : IsCoprime (A - m) (A + m) := by
    have h1 : IsCoprime (A - m) (2 * A) := by
      rw [hA, ← pow_succ']
      refine IsCoprime.pow_right ?_
      obtain ⟨r, hr⟩ := hodd'.1
      exact ⟨1, -r, by rw [hr]; ring⟩
    have := h1.add_mul_left_right (-1)
    rwa [show 2 * A + (A - m) * -1 = A + m by ring] at this
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop hL hfac
  have hb0 : 0 < A + m := by linarith
  have ha0 : 0 < A - m := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hb0.le
    linarith
  have hapos : 0 < a := hL.pow_pos_iff.1 (ha ▸ ha0)
  have hbpos : 0 < b := hL.pow_pos_iff.1 (hb ▸ hb0)
  have hab : a * b = D := by
    apply hL.strictMono_pow.injective
    simp only [mul_pow, ← ha, ← hb, hfac]
  have haodd : ¬ (2 : ℤ) ∣ a := by
    intro h2
    have : (2 : ℤ) ∣ D := hab ▸ h2.mul_right b
    obtain ⟨r, hr⟩ := hDodd
    omega
  have hbodd : ¬ (2 : ℤ) ∣ b := by
    intro h2
    have : (2 : ℤ) ∣ D := hab ▸ h2.mul_left a
    obtain ⟨r, hr⟩ := hDodd
    omega
  have hsum : a ^ L - (-b) ^ L = 2 ^ (h * L + 1) := by
    rw [hL.neg_pow, ← ha, ← hb, pow_succ, ← hA]; ring
  have hmult : emultiplicity (2 : ℤ) (a ^ L - (-b) ^ L) = emultiplicity 2 (a - -b) :=
    emultiplicity_pow_sub_pow_of_prime Int.prime_two (by omega) haodd (by
      obtain ⟨r, hr⟩ := hL
      push_cast [hr]; omega)
  have hdvd : (2 : ℤ) ^ (h * L + 1) ∣ a - -b := by
    apply pow_dvd_of_le_emultiplicity
    rw [← hmult]
    exact le_emultiplicity_of_pow_dvd (hsum ▸ dvd_rfl)
  have hle := Int.le_of_dvd (by linarith) hdvd
  rw [← hsum, hL.neg_pow] at hle
  have haL : a ≤ a ^ L := le_self_pow₀ hapos (by omega)
  have hbL : b ≤ b ^ L := le_self_pow₀ hbpos (by omega)
  have hbig : a < a ^ L ∨ b < b ^ L := by
    by_contra hcon
    push Not at hcon
    have ha1 : a = 1 := by
      by_contra hne
      exact absurd (lt_self_pow₀ (by omega : 1 < a) (by omega : 1 < L)) (not_lt.2 hcon.1)
    have hb1 : b = 1 := by
      by_contra hne
      exact absurd (lt_self_pow₀ (by omega : 1 < b) (by omega : 1 < L)) (not_lt.2 hcon.2)
    rw [ha1, hb1] at hab
    linarith
  rcases hbig with h1 | h1 <;> linarith

/-- A square value for odd `d ≥ 3` and `L = 2 * k + 1` with `k ≥ 1` forces `d = 3` and `k = 1`. -/
private theorem odd_case {d k : ℕ} (hd : 3 ≤ d) (hdo : Odd d) (hk : 1 ≤ k) (m : ℤ)
    (heq : (2 ^ d : ℤ) ^ (2 * k + 1) - (2 ^ d - 1) ^ (2 * k + 1) = m ^ 2) : d = 3 ∧ k = 1 := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D + 1 = 2 ^ d := ⟨2 ^ d - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hDZ : (2 : ℤ) ^ d - 1 = D := by
    have : ((D : ℤ) + 1) = 2 ^ d := by exact_mod_cast hD
    linarith
  have h2D : D % 2 = 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ] at hD; omega
  have h3D : D % 3 = 1 := by
    obtain ⟨c, rfl⟩ := hdo
    have : 2 ^ (2 * c + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [← hD] at this
    omega
  have hprime : ∀ p : ℕ, p.Prime → p ∣ D → 5 ≤ p := by
    intro p hp hpD
    by_contra hlt
    have h2 := hp.two_le
    interval_cases p
    · omega
    · omega
    · revert hp; norm_num
  -- the odd solution, with the sign of `x` chosen so that `x ≡ y (mod 4)`
  have hyodd : Odd ((D : ℤ) ^ k) := Odd.pow ⟨D / 2, by omega⟩
  have hsol : m ^ 2 + (2 ^ d - 1) * ((D : ℤ) ^ k) ^ 2 = 2 ^ (d * (2 * k + 1)) := by
    rw [← heq, hDZ, pow_mul]; ring
  have hmodd : Odd m := by
    have h1 : Odd (m ^ 2) := by
      have h2 : Even ((2 : ℤ) ^ (d * (2 * k + 1))) :=
        (even_two).pow_of_ne_zero (by positivity)
      have h3 : Odd ((2 ^ d - 1) * ((D : ℤ) ^ k) ^ 2) := by
        rw [hDZ]; exact Odd.mul ⟨D / 2, by omega⟩ hyodd.pow
      rw [show m ^ 2 = 2 ^ (d * (2 * k + 1)) - (2 ^ d - 1) * ((D : ℤ) ^ k) ^ 2 by linarith]
      exact h2.sub_odd h3
    exact (Int.odd_pow.1 h1).resolve_right (by norm_num)
  obtain ⟨x, hx2, hx4⟩ : ∃ x : ℤ, x ^ 2 = m ^ 2 ∧ 4 ∣ x - (D : ℤ) ^ k := by
    obtain ⟨u, hu⟩ := hmodd
    obtain ⟨v, hv⟩ := hyodd
    rcases Int.even_or_odd' (u - v) with ⟨w, hw | hw⟩
    · exact ⟨m, rfl, w, by rw [hu, hv]; linarith⟩
    · exact ⟨-m, by ring, -(w + v + 1), by rw [hu, hv]; linarith⟩
  obtain ⟨s, hs, hpow⟩ := odd_solution_eq_pow hd _ x ((D : ℤ) ^ k) hyodd hx4 (hx2 ▸ hsol)
  rw [hDZ] at hpow
  have him : ((D : ℤ) ^ k) ∣ ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ (s + 1)).im := by
    have h2 : ((2 : ℤ√(-(D : ℤ))) ^ s * ⟨x, (D : ℤ) ^ k⟩).im = 2 ^ s * (D : ℤ) ^ k := by
      rw [show (2 : ℤ√(-(D : ℤ))) ^ s = ((2 ^ s : ℤ) : ℤ√(-(D : ℤ))) by push_cast; rfl,
        Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]
    rcases hpow with hpow | hpow
    · rw [← hpow, h2]; exact dvd_mul_left _ _
    · rw [← neg_neg ((⟨1, 1⟩ : ℤ√(-(D : ℤ))) ^ (s + 1)), ← hpow, Zsqrtd.im_neg, h2]
      exact (dvd_mul_left _ _).neg_right
  have hle : D ^ k ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) (pow_dvd_index hprime him)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  rw [show e + 3 - 2 = e + 1 by omega] at hs
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨rfl, ?_⟩
    have hD7 : D = 7 := by norm_num at hD; omega
    subst hD7
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hb : 1 + j * 6 ≤ 7 ^ j := by
      have := one_add_mul_le_pow (a := (6 : ℤ)) (by norm_num) j
      norm_num at this
      exact_mod_cast this
    rw [pow_add] at hle
    omega
  · exfalso
    have hD15 : 15 ≤ D := by
      have : 2 ^ 4 ≤ 2 ^ (e + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hb : 1 + k * 14 ≤ D ^ k := by
      have := one_add_mul_le_pow (a := (14 : ℤ)) (by norm_num) k
      norm_num at this
      exact (by exact_mod_cast this : 1 + k * 14 ≤ 15 ^ k).trans (Nat.pow_le_pow_left hD15 k)
    have hs14 : 14 * k ≤ s := by omega
    nlinarith [Nat.mul_le_mul_right (e + 1) hs14, Nat.mul_le_mul he hk]

/-- For `d ≥ 1`, the difference of the `L`-th powers of `2 ^ d` and `2 ^ d - 1` is a perfect
square exactly when `L ≤ 1` or `d = L = 3`. -/
theorem isSquare_two_pow_pow_sub_iff (d L : ℕ) (hd : 1 ≤ d) :
    IsSquare ((2 ^ d : ℤ) ^ L - (2 ^ d - 1) ^ L) ↔ L ≤ 1 ∨ (d = 3 ∧ L = 3) := by
  constructor
  · rintro ⟨m, hm⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hL, hne⟩ := hcon
    have h4 : (4 : ℤ) ∣ (2 ^ d) ^ L := by
      rw [← pow_mul]
      exact (pow_dvd_pow (2 : ℤ) (show 2 ≤ d * L by nlinarith) : (2 : ℤ) ^ 2 ∣ _)
    have hmod : ∀ n : ℤ, n * n % 4 = 0 ∨ n * n % 4 = 1 := by
      intro n
      rcases Int.even_or_odd' n with ⟨c, rfl | rfl⟩
      · left; ring_nf; omega
      · right; ring_nf; omega
    -- a value congruent to `-1` modulo four is not a square
    have hkey : ¬ (4 : ℤ) ∣ (2 ^ d - 1) ^ L - 1 := by
      intro h
      have := hmod m
      omega
    rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
    · apply hkey
      have hodd : Odd ((2 ^ d - 1 : ℤ) ^ k) :=
        Odd.pow (((even_two).pow_of_ne_zero (by omega)).sub_odd odd_one)
      have := Int.sq_emod_four_eq_one_of_odd hodd
      rw [mul_comm, pow_mul]
      omega
    · rcases Nat.even_or_odd' d with ⟨h, rfl | rfl⟩
      · exact even_case (h := h) (by omega) ⟨k, rfl⟩ (by omega) |m| (abs_nonneg m)
          (by rw [sq_abs, hm, sq])
      · rcases Nat.eq_zero_or_pos h with rfl | hh
        · apply hkey; norm_num
        · obtain ⟨h1, h2⟩ := odd_case (k := k) (by omega) ⟨h, rfl⟩ (by omega) m (by rw [hm, sq])
          exact hne h1 (by omega)
  · rintro (hL | ⟨rfl, rfl⟩)
    · interval_cases L
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by ring⟩
    · exact ⟨13, by norm_num⟩

end D5.S3.Factorization.PowerTwoDifferenceSquare
