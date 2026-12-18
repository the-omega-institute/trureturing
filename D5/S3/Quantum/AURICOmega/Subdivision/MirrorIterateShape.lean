/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorIterateShape
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorIterateShape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over a field K of characteristic zero, with m the minimal polynomial of mu over Q, d its degree, h(s) = mu s + 2, h_c(s) = c s + 2 and k >= 1: for every rational r, h^k(1) = r implies 1 <= d <= k; if k = d, h^k(1) = r exactly when m_i = 2 for 1 <= i < k and m_0 = 2 - r; if k = d + 1, h^k(1) = r exactly when for some rational c, m_i = h_c^(k-1-i)(1) for i < k and r = h_c^k(1); and h^k(1) is a / b with a even and b odd integers exactly when mu is such a number, or k = d, m_i = 2 for 1 <= i < k and m_0 is such a number, or k = d + 1 and m_i = h_c^(k-1-i)(1) for i < k with c such a rational number; the proof divides W_k - r, where W_k = X^k + 2 X^(k-1) + ... + 2 has W_k(mu) = h^k(1), by m, normalises b W_k - a to a monic integer polynomial with root b mu, divides it by the minimal polynomial of b mu over Z, whose degree is d, and compares the factorisation modulo 2 and the linear coefficient modulo 4. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Let `K` be a field of characteristic zero, `μ ∈ K`, `m = minpoly ℚ μ` of degree `d`,
`h s = μ * s + 2`, `h_c s = c * s + 2` for `c ∈ ℚ`, and write `E(x)` when `b * x = a` for some even
integer `a` and odd integer `b`.

`iterate_two_adic_iff_shape`: for `k ≥ 1` and every `r ∈ ℚ`,
* if `h^[k] 1 = r`, then `1 ≤ d ≤ k`;
* if `k = d`, then `h^[k] 1 = r` exactly when `m.coeff i = 2` for `1 ≤ i < k` and
  `m.coeff 0 = 2 - r`;
* if `k = d + 1`, then `h^[k] 1 = r` exactly when, for some `c ∈ ℚ`,
  `m.coeff i = h_c^[k - 1 - i] 1` for `i < k` and `r = h_c^[k] 1`;

and `E(h^[k] 1)` holds exactly when `E(μ)`, or `k = d`, `m.coeff i = 2` for `1 ≤ i < k` and
`E(m.coeff 0)`, or `k = d + 1` and `m.coeff i = h_c^[k - 1 - i] 1` for `i < k` with `E(c)`.

With `W 0 = 1`, `W (k + 1) = X * W k + 2` in `ℤ[X]`, `h^[k] 1 = W k (μ)`, and for `k ≥ 1`,
`W k = X ^ k + 2 X ^ (k - 1) + ... + 2 X + 2`.

Rational values. If `h^[k] 1 = r ∈ ℚ` with `k ≥ 1`, then `V = W k - r` is monic of degree `k` with
root `μ`, so `μ` is algebraic, `m` divides `V` and `1 ≤ d ≤ k`. For `k = d`, `m = V`, which gives
the coefficients. For `k = d + 1`, `V = m * (X - c)`; comparing coefficients gives the shape, and
the second value below gives `r = h_c^[k] 1`.

Values. In the first shape `m` is monic and `m = W d - (2 - m.coeff 0)`; in the second,
`(X - c) * m = W (d + 1) - h_c^[d + 1] 1`. Evaluating at `μ` gives the values `2 - m.coeff 0` and
`h_c^[d + 1] 1`; they give the converse directions at `k = d` and `k = d + 1`.

Transfer. If `b * x = a` with `a` even and `b` odd, then `b ^ k * h_x^[k] 1` is an even integer for
`k ≥ 1`. For `x ∈ ℚ` with numerator `α` and denominator `β`, `β ^ k * h_x^[k] 1 = N k` with
`N 0 = 1`, `N (k + 1) = α * N k + 2 * β ^ (k + 1)`; if `b * h_x^[k] 1 = a` with `a` even and `b`
odd, an odd `α` makes `N k` odd and `b * N k = a * β ^ k` impossible, so `α` is even and `β` odd.

The degree bound. Let `b * h^[k] 1 = a` with `a` even, `b` odd and `d ≥ 2`. The integer polynomial
`T₀ = b * W k - a` has degree `k`, leading coefficient `b` and root `μ`, so
`M = integralNormalization T₀` is monic of degree `k` with root `ν = b * μ`, and
`M.coeff i = T₀.coeff i * b ^ (k - 1 - i)` for `i < k`. The minimal polynomial `g` of `ν` over
`ℤ` divides `M` (`minpoly.isIntegrallyClosed_dvd`), `M = g * S`, and `g` has degree `d`
(`minpoly.isIntegrallyClosed_eq_field_fractions'`, `IsIntegrallyClosed.minpoly_smul`). Modulo
`2`, `M ≡ X ^ k`, and additivity of the trailing degree in `(ZMod 2)[X]` makes the coefficients of
`g` below `d` and of `S` below its degree even. If `S` has degree at least `2`, the linear
coefficient `2 * b ^ (k - 1)` of `M` equals `g₀ * S₁ + g₁ * S₀`, a multiple of `4`, against `b` odd;
so `k ≤ d + 1`.

The equivalence. From `E(h^[k] 1)`, `h^[k] 1 = r = a / b ∈ ℚ`, so `1 ≤ d ≤ k`. For `d = 1`,
`μ ∈ ℚ` and the transfer gives `E(μ)`. For `d ≥ 2`, the degree bound leaves `k = d` and
`k = d + 1`; the rational values give the shapes, `E(m.coeff 0)` from
`b * m.coeff 0 = 2 * b - a`, and `E(c)` from `r = h_c^[k] 1` and the transfer. Conversely, each
branch gives `E(h^[k] 1)` by the transfer and the values.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape

open Polynomial

/-- The integer polynomials `W 0 = 1`, `W (k + 1) = X * W k + C 2`. -/
private noncomputable def W : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => X * W k + C 2

/-- `W k` evaluated at `x` is the `k`-th iterate of `s ↦ x * s + 2` at `1`. -/
private theorem aeval_W {A : Type*} [CommRing A] (x : A) (k : ℕ) :
    aeval x (W k) = (fun s : A => x * s + 2)^[k] 1 := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [W, map_add, map_mul, aeval_X, map_ofNat]

/-- The coefficients of `W k`: `1` at `k`, `2` below `k`, `0` above. -/
private theorem coeff_W (k i : ℕ) :
    (W k).coeff i = if i = k then 1 else if i < k then 2 else 0 := by
  induction k generalizing i with
  | zero =>
    rcases i with _ | i <;> simp [W, coeff_one]
  | succ k ih =>
    rcases i with _ | i
    · simp [W]
    · simp only [W, coeff_add, coeff_X_mul, coeff_C, ih]
      simp only [Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right, Nat.add_one_ne_zero,
        ite_false, add_zero]

/-- The rational polynomial `V k r = W k - r`. -/
private noncomputable def V (k : ℕ) (r : ℚ) : ℚ[X] := (W k).map (Int.castRingHom ℚ) - C r

/-- The coefficients of `V k r`. -/
private theorem coeff_V (k : ℕ) (r : ℚ) (i : ℕ) :
    (V k r).coeff i = (if i = k then 1 else if i < k then 2 else 0) - (if i = 0 then r else 0) := by
  simp only [V, coeff_sub, coeff_map, coeff_W, coeff_C]
  split_ifs <;> simp

/-- `V k r` evaluated at `μ` is `W k (μ) - r`. -/
private theorem aeval_V {K : Type*} [Field K] [CharZero K] (μ : K) (k : ℕ) (r : ℚ) :
    aeval μ (V k r) = aeval μ (W k) - r := by
  rw [V, map_sub, aeval_C, ← algebraMap_int_eq, aeval_map_algebraMap, eq_ratCast]

/-- For `k ≥ 1`, `V k r` is monic of degree `k`. -/
private theorem monic_V {k : ℕ} (hk : 1 ≤ k) (r : ℚ) :
    (V k r).natDegree = k ∧ (V k r).Monic := by
  have hdeg : (V k r).natDegree = k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_V]
      simp [show i ≠ k by omega, show ¬ i < k by omega, show i ≠ 0 by omega]
    · rw [coeff_V]
      simp [show k ≠ 0 by omega]
  refine ⟨hdeg, ?_⟩
  rw [Monic, leadingCoeff, hdeg, coeff_V]
  simp [show k ≠ 0 by omega]

/-- If `V (d + 1) r = m * (X - C c)` with `m` of degree `d`, then `m.coeff i = h_c^[d - i] 1` for
`i ≤ d`, where `h_c s = c * s + 2`. -/
private theorem coeff_of_eq_mul {m : ℚ[X]} {d : ℕ} (hd : m.natDegree = d) {c r : ℚ}
    (h : V (d + 1) r = m * (X - C c)) :
    ∀ i < d + 1, m.coeff i = (fun s : ℚ => c * s + 2)^[d + 1 - 1 - i] 1 := by
  have hc : ∀ i, (V (d + 1) r).coeff (i + 1) = m.coeff i - m.coeff (i + 1) * c := by
    intro i; rw [h, coeff_mul_X_sub_C]
  have key : ∀ n ≤ d, m.coeff (d - n) = (fun s : ℚ => c * s + 2)^[n] 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := hc d
      rw [coeff_V, coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < d + 1)] at h1
      simp only [ite_true, Nat.add_one_ne_zero, ite_false, sub_zero, zero_mul] at h1
      simpa using h1.symm
    | succ n ih =>
      intro hn
      have h1 := hc (d - (n + 1))
      rw [show d - (n + 1) + 1 = d - n by omega, ih (by omega), coeff_V] at h1
      rw [Function.iterate_succ_apply']
      simp only [show d - n ≠ d + 1 by omega, show d - n < d + 1 by omega,
        show d - n ≠ 0 by omega, ite_false, ite_true, sub_zero] at h1
      linear_combination -h1
  intro i hi
  rw [show d + 1 - 1 - i = d - i by omega, ← key (d - i) (by omega),
    show d - (d - i) = i by omega]

/-- The value in the shape `k = d`: if `k = d ≥ 1` and `m.coeff i = 2` for `1 ≤ i < k`, then
`h^[k] 1 = 2 - m.coeff 0`. -/
private theorem value_eq {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ} (hk : 1 ≤ k)
    (hkd : k = (minpoly ℚ μ).natDegree)
    (hc : ∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) :
    (fun s : K => μ * s + 2)^[k] 1 = ((2 - (minpoly ℚ μ).coeff 0 : ℚ) : K) := by
  set m := minpoly ℚ μ with hm
  have hint : IsIntegral ℚ μ := by
    by_contra hni
    have h0 : m = 0 := minpoly.eq_zero hni
    rw [h0, natDegree_zero] at hkd
    omega
  have hmon : m.coeff k = 1 := by
    have := minpoly.monic hint
    rwa [Monic, leadingCoeff, ← hm, ← hkd] at this
  have hV : V k (2 - m.coeff 0) = m := by
    ext i
    rw [coeff_V]
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega]
      · simp [show i ≠ k by omega, hi, show i ≠ 0 by omega, hc i hi0 hi]
    · simp [show i ≠ 0 by omega, hmon]
    · rw [coeff_eq_zero_of_natDegree_lt (p := m) (n := i) (by omega)]
      simp [show i ≠ k by omega, show ¬ i < k by omega, show i ≠ 0 by omega]
  have h := congrArg (aeval μ) hV
  rw [aeval_V, minpoly.aeval, aeval_W] at h
  linear_combination h

/-- The value in the shape `k = d + 1`: if `m.coeff i = h_c^[k - 1 - i] 1` for `i < k`, then
`h^[k] 1 = h_c^[k] 1`. -/
private theorem value_succ {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ} (c : ℚ)
    (hkd : k = (minpoly ℚ μ).natDegree + 1)
    (hc : ∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1) :
    (fun s : K => μ * s + 2)^[k] 1 = (((fun s : ℚ => c * s + 2)^[k] 1 : ℚ) : K) := by
  set m := minpoly ℚ μ with hm
  set d := m.natDegree with hd
  set hc' := fun s : ℚ => c * s + 2 with hhc
  have hc'' : ∀ i < d + 1, m.coeff i = hc'^[d - i] 1 := by
    intro i hi
    rw [hc i (by omega), show k - 1 - i = d - i by omega]
  have hstep : ∀ n : ℕ, hc'^[n + 1] 1 - hc'^[n] 1 * c = 2 := fun n => by
    rw [Function.iterate_succ_apply']
    show c * hc'^[n] 1 + 2 - hc'^[n] 1 * c = 2
    ring
  have hV : V (d + 1) (hc'^[d + 1] 1) = m * (X - C c) := by
    ext n
    rw [coeff_V]
    rcases n with _ | i
    · rw [mul_coeff_zero, hc'' 0 (by omega), Function.iterate_succ_apply']
      simp [hhc]
      ring
    · rw [coeff_mul_X_sub_C]
      rcases Nat.lt_trichotomy i d with hi | hi | hi
      · rw [hc'' i (by omega), hc'' (i + 1) (by omega),
          show d - i = (d - (i + 1)) + 1 by omega, hstep]
        simp [show i ≠ d by omega, show i < d by omega]
      · rw [hc'' i (by omega), coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i + 1),
          show d - i = 0 by omega]
        simp [hi]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i + 1)]
        simp [show i ≠ d by omega, show ¬ i < d by omega]
  have h := congrArg (aeval μ) hV
  rw [aeval_V, map_mul, minpoly.aeval, zero_mul, aeval_W] at h
  rw [hkd]
  linear_combination h

/-- If `h^[k] 1 = r` with `k ≥ 1` and `r ∈ ℚ`, then `μ` is integral over `ℚ`, its minimal
polynomial divides `V k r`, and its degree `d` satisfies `1 ≤ d ≤ k`. -/
private theorem minpoly_dvd_of_value {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ}
    (hk : 1 ≤ k) {r : ℚ} (h : (fun s : K => μ * s + 2)^[k] 1 = (r : K)) :
    IsIntegral ℚ μ ∧ minpoly ℚ μ ∣ V k r ∧ 1 ≤ (minpoly ℚ μ).natDegree ∧
      (minpoly ℚ μ).natDegree ≤ k := by
  obtain ⟨hVdeg, hVmon⟩ := monic_V hk r
  have hVμ : aeval μ (V k r) = 0 := by rw [aeval_V, aeval_W, h, sub_self]
  have hint : IsIntegral ℚ μ := ⟨V k r, hVmon, hVμ⟩
  have hdvd : minpoly ℚ μ ∣ V k r := minpoly.dvd ℚ μ hVμ
  refine ⟨hint, hdvd, minpoly.natDegree_pos hint, ?_⟩
  have := natDegree_le_of_dvd hdvd hVmon.ne_zero
  omega

/-- The shape at `k = d` from a rational value: if `k = d ≥ 1` and `h^[k] 1 = r`, then
`m.coeff i = 2` for `1 ≤ i < k` and `m.coeff 0 = 2 - r`. -/
private theorem shape_eq_of_value {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ}
    (hk : 1 ≤ k) (hkd : k = (minpoly ℚ μ).natDegree) {r : ℚ}
    (h : (fun s : K => μ * s + 2)^[k] 1 = (r : K)) :
    (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧ (minpoly ℚ μ).coeff 0 = 2 - r := by
  obtain ⟨hint, hdvd, -, -⟩ := minpoly_dvd_of_value hk h
  obtain ⟨hVdeg, hVmon⟩ := monic_V hk r
  have heq : V k r = minpoly ℚ μ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hVmon hdvd (by omega)
  refine ⟨fun i hi1 hik => ?_, ?_⟩
  · rw [← heq, coeff_V]
    simp [show i ≠ k by omega, hik, show i ≠ 0 by omega]
  · rw [← heq, coeff_V]
    simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega]

/-- The shape at `k = d + 1` from a rational value: if `k = d + 1` and `h^[k] 1 = r`, then for
some `c ∈ ℚ`, `m.coeff i = h_c^[k - 1 - i] 1` for `i < k` and `r = h_c^[k] 1`. -/
private theorem shape_succ_of_value {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ}
    (hk : 1 ≤ k) (hkd : k = (minpoly ℚ μ).natDegree + 1) {r : ℚ}
    (h : (fun s : K => μ * s + 2)^[k] 1 = (r : K)) :
    ∃ c : ℚ, (∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1) ∧
      r = (fun s : ℚ => c * s + 2)^[k] 1 := by
  obtain ⟨hint, ⟨S, hS⟩, -, -⟩ := minpoly_dvd_of_value hk h
  obtain ⟨hVdeg, hVmon⟩ := monic_V hk r
  have hmmon := minpoly.monic hint
  have hSmon : S.Monic := hmmon.of_mul_monic_left (hS ▸ hVmon)
  have hSdeg : S.natDegree = 1 := by
    have := hmmon.natDegree_mul hSmon
    rw [← hS, hVdeg] at this
    omega
  have hSeq : S = X - C (-S.coeff 0) := by
    rw [C_neg, sub_neg_eq_add]; exact hSmon.eq_X_add_C hSdeg
  have hshape : ∀ i < k,
      (minpoly ℚ μ).coeff i = (fun s : ℚ => -S.coeff 0 * s + 2)^[k - 1 - i] 1 := by
    have h1 := coeff_of_eq_mul (m := minpoly ℚ μ) (d := (minpoly ℚ μ).natDegree) rfl (r := r)
      (c := -S.coeff 0) (by rw [← hkd, hS, ← hSeq])
    rw [hkd]
    exact h1
  refine ⟨-S.coeff 0, hshape, ?_⟩
  have hval := value_succ (-S.coeff 0) hkd hshape
  rw [h] at hval
  exact_mod_cast hval

/-- If `b * x = a` with `a` even and `b` odd, then `b ^ (k + 1) * h_x^[k + 1] 1` is an even
integer, with `h_x s = x * s + 2`. -/
private theorem two_adic_iterate {K : Type*} [Field K] {x : K} {a b : ℤ} (ha : Even a)
    (hb : Odd b) (hx : (b : K) * x = a) (k : ℕ) :
    ∃ a' b' : ℤ, Even a' ∧ Odd b' ∧
      (b' : K) * (fun s : K => x * s + 2)^[k + 1] 1 = (a' : K) := by
  have key : ∀ n : ℕ, ∃ N : ℤ, Even N ∧
      (b : K) ^ (n + 1) * (fun s : K => x * s + 2)^[n + 1] 1 = (N : K) := by
    intro n
    induction n with
    | zero =>
      refine ⟨a + 2 * b, ha.add (even_two_mul b), ?_⟩
      simp only [zero_add, pow_one, Function.iterate_one, mul_one]
      push_cast
      linear_combination hx
    | succ n ih =>
      obtain ⟨N, hN, hNe⟩ := ih
      refine ⟨a * N + 2 * b ^ (n + 2), (hN.mul_left a).add (even_two_mul _), ?_⟩
      rw [Function.iterate_succ_apply']
      push_cast
      linear_combination (b : K) ^ (n + 1) * (fun s : K => x * s + 2)^[n + 1] 1 * hx +
        (a : K) * hNe
  obtain ⟨N, hN, hNe⟩ := key k
  exact ⟨N, b ^ (k + 1), hN, hb.pow, by push_cast; exact hNe⟩

/-- Over `ℚ`: if `b * h_x^[k] 1 = a` with `a` even and `b` odd, then `x` has an even
numerator over an odd denominator. -/
private theorem two_adic_of_iterate {x : ℚ} {k : ℕ} {a b : ℤ} (ha : Even a)
    (hb : Odd b) (h : (b : ℚ) * (fun s : ℚ => x * s + 2)^[k] 1 = a) :
    ∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * x = a := by
  have hx : ((x.den : ℤ) : ℚ) * x = x.num := by
    push_cast; rw [mul_comm]; exact Rat.mul_den_eq_num x
  have key : ∀ n : ℕ, ∃ N : ℤ, (Odd x.num → Odd N) ∧
      ((x.den : ℤ) : ℚ) ^ n * (fun s : ℚ => x * s + 2)^[n] 1 = (N : ℚ) := by
    intro n
    induction n with
    | zero => exact ⟨1, fun _ => odd_one, by simp⟩
    | succ n ih =>
      obtain ⟨N, hN, hNe⟩ := ih
      refine ⟨x.num * N + 2 * (x.den : ℤ) ^ (n + 1),
        fun ho => (ho.mul (hN ho)).add_even (even_two_mul _), ?_⟩
      rw [Function.iterate_succ_apply']
      push_cast
      push_cast at hx hNe
      linear_combination (x.den : ℚ) ^ n * (fun s : ℚ => x * s + 2)^[n] 1 * hx +
        (x.num : ℚ) * hNe
  obtain ⟨N, hN, hNe⟩ := key k
  have hZ : b * N = a * (x.den : ℤ) ^ k := by
    have : (b : ℚ) * N = a * ((x.den : ℤ) : ℚ) ^ k := by
      rw [← hNe, ← h]; ring
    exact_mod_cast this
  have hnum : Even x.num := by
    by_contra hodd
    have hNo := hN (Int.not_even_iff_odd.mp hodd)
    have h1 : Odd (b * N) := hb.mul hNo
    rw [hZ] at h1
    exact Int.not_even_iff_odd.mpr h1 ((ha.mul_right _))
  have hden : Odd (x.den : ℤ) := by
    by_contra hev
    have h2 : 2 ∣ x.num.natAbs := by
      rw [← even_iff_two_dvd, Int.natAbs_even]; exact hnum
    have h3 : 2 ∣ x.den := by
      rw [← even_iff_two_dvd, ← Int.even_coe_nat]; exact Int.not_odd_iff_even.mp hev
    have := Nat.dvd_gcd h2 h3
    rw [Nat.Coprime.gcd_eq_one x.reduced] at this
    omega
  exact ⟨x.num, x.den, hnum, hden, hx⟩

/-- If `b * W k (μ) = a` with `k ≥ 1`, `a` even and `b` odd, and the minimal polynomial of `μ`
over `ℚ` has degree `d ≥ 2`, then `k ≤ d + 1`. -/
private theorem le_natDegree_add_one {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ}
    (hk : 1 ≤ k) {a b : ℤ} (ha : Even a) (hb : Odd b) (h : (b : K) * aeval μ (W k) = a)
    (hd : 2 ≤ (minpoly ℚ μ).natDegree) : k ≤ (minpoly ℚ μ).natDegree + 1 := by
  set d := (minpoly ℚ μ).natDegree with hd_def
  have hb0 : b ≠ 0 := by rintro rfl; exact Int.not_even_iff_odd.mpr hb ⟨0, rfl⟩
  -- `T₀ = b W k - a`
  set T : ℤ[X] := C b * W k - C a with hT_def
  have hTcoeff : ∀ i, T.coeff i =
      b * (if i = k then 1 else if i < k then 2 else 0) - (if i = 0 then a else 0) := by
    intro i; simp only [hT_def, coeff_sub, coeff_C_mul, coeff_W, coeff_C]
  have hTdeg : T.natDegree = k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hTcoeff]
      simp [show i ≠ k by omega, show ¬ i < k by omega, show i ≠ 0 by omega]
    · rw [hTcoeff]
      simp [show k ≠ 0 by omega, hb0]
  have hTlc : T.leadingCoeff = b := by
    rw [leadingCoeff, hTdeg, hTcoeff]; simp [show k ≠ 0 by omega]
  have hT0 : T ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hTdeg; omega
  have hTμ : aeval μ T = 0 := by
    rw [hT_def, map_sub, map_mul, aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast,
      h, sub_self]
  -- `M = integralNormalization T₀` is monic of degree `k` with root `ν = b μ`
  set M := integralNormalization T with hM_def
  have hMmon : M.Monic := monic_integralNormalization hT0
  have hMdeg : M.natDegree = k := by rw [hM_def, natDegree_integralNormalization, hTdeg]
  have hMν : aeval ((b : K) * μ) M = 0 := by
    have := integralNormalization_aeval_eq_zero hTμ (fun x hx => by
      rwa [algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hx)
    rwa [hTlc, algebraMap_int_eq, eq_intCast] at this
  have hMcoeff : ∀ i < k, M.coeff i = T.coeff i * b ^ (k - 1 - i) := by
    intro i hi
    rw [hM_def, integralNormalization_coeff_ne_natDegree (by omega), hTlc, hTdeg]
  -- the minimal polynomial `g` of `ν` over `ℤ` divides `M`
  have hνint : IsIntegral ℤ ((b : K) * μ) := ⟨M, hMmon, hMν⟩
  set g := minpoly ℤ ((b : K) * μ) with hg_def
  have hgmon : g.Monic := minpoly.monic hνint
  obtain ⟨S, hS⟩ := minpoly.isIntegrallyClosed_dvd hνint hMν
  have hSmon : S.Monic := hgmon.of_mul_monic_left (hS ▸ hMmon)
  -- `g` has degree `d`
  have hμint : IsIntegral ℚ μ := by
    by_contra hni
    rw [hd_def, minpoly.eq_zero hni, natDegree_zero] at hd
    omega
  have hgdeg : g.natDegree = d := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hνint
    have h2 : (b : K) * μ = (b : ℚ) • μ := by
      rw [Algebra.smul_def, map_intCast]
    have h3 := IsIntegrallyClosed.minpoly_smul (R := ℚ) (r := (b : ℚ))
      (by exact_mod_cast hb0) hμint
    rw [← h2, h1] at h3
    have h4 := congrArg natDegree h3
    rwa [natDegree_scaleRoots, hgmon.natDegree_map] at h4
  have hdegsum : k = d + S.natDegree := by
    rw [← hMdeg, hS, hgmon.natDegree_mul hSmon, hgdeg]
  -- modulo `2`, `M ≡ X ^ k`
  set φ := Int.castRingHom (ZMod 2) with hφ
  have hbφ : ((b : ℤ) : ZMod 2) = 1 := (ZMod.intCast_eq_one_iff_odd).mpr hb
  have haφ : ((a : ℤ) : ZMod 2) = 0 := (ZMod.intCast_eq_zero_iff_even).mpr ha
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hMφ : M.map φ = X ^ k := by
    ext i
    rw [coeff_map, coeff_X_pow]
    rcases Nat.lt_trichotomy i k with hi | rfl | hi
    · rw [hMcoeff i hi, hTcoeff]
      by_cases hi0 : i = 0
      · simp [φ, hi0, show (0 : ℕ) ≠ k by omega, hi0 ▸ hi, haφ, h2]
      · simp [φ, hi0, show i ≠ k by omega, hi, h2]
    · rw [← hMdeg, hMmon.coeff_natDegree, hMdeg]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < i)]
      simp [show i ≠ k by omega]
  have hprod : g.map φ * S.map φ = X ^ k := by
    rw [← Polynomial.map_mul, ← hS, hMφ]
  have hXk : (X ^ k : (ZMod 2)[X]) ≠ 0 := pow_ne_zero k X_ne_zero
  have hgφ0 : g.map φ ≠ 0 := left_ne_zero_of_mul (hprod ▸ hXk)
  have hSφ0 : S.map φ ≠ 0 := right_ne_zero_of_mul (hprod ▸ hXk)
  have htr := natTrailingDegree_mul hgφ0 hSφ0
  rw [hprod, natTrailingDegree_X_pow] at htr
  have htrg := natTrailingDegree_le_natDegree (g.map φ)
  have htrS := natTrailingDegree_le_natDegree (S.map φ)
  have hgd : (g.map φ).natDegree ≤ d := hgdeg ▸ natDegree_map_le
  have hSd : (S.map φ).natDegree ≤ S.natDegree := natDegree_map_le
  have hgeven : ∀ j, j < d → Even (g.coeff j) := by
    intro j hj
    have := coeff_eq_zero_of_lt_natTrailingDegree (p := g.map φ) (n := j) (by omega)
    rw [coeff_map] at this
    exact (ZMod.intCast_eq_zero_iff_even).mp (by simpa [φ] using this)
  have hSeven : ∀ j, j < S.natDegree → Even (S.coeff j) := by
    intro j hj
    have := coeff_eq_zero_of_lt_natTrailingDegree (p := S.map φ) (n := j) (by omega)
    rw [coeff_map] at this
    exact (ZMod.intCast_eq_zero_iff_even).mp (by simpa [φ] using this)
  -- modulo `4`, the linear coefficient
  by_contra hkd
  have hf2 : 2 ≤ S.natDegree := by omega
  obtain ⟨y0, hy0⟩ := hSeven 0 (by omega)
  obtain ⟨y1, hy1⟩ := hSeven 1 (by omega)
  obtain ⟨x0, hx0⟩ := hgeven 0 (by omega)
  obtain ⟨x1, hx1⟩ := hgeven 1 (by omega)
  have hM1 : M.coeff 1 = 2 * b ^ (k - 1) := by
    rw [hMcoeff 1 (by omega), hTcoeff]
    simp only [show (1 : ℕ) ≠ k by omega, show 1 < k by omega, ite_false, ite_true,
      one_ne_zero, sub_zero]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show j + 2 - 1 - 1 = j by omega, show j + 2 - 1 = j + 1 by omega, pow_succ]
    ring
  rw [hS, mul_coeff_one, hx0, hx1, hy0, hy1] at hM1
  have hodd : Odd (b ^ (k - 1)) := hb.pow
  apply Int.not_even_iff_odd.mpr hodd
  refine ⟨x0 * y1 + x1 * y0, mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
  linear_combination -hM1

/-- **Two-adic iterates and the shape of the minimal polynomial.** Let `K` be a field of
characteristic zero, `μ ∈ K`, `m = minpoly ℚ μ` of degree `d`, `h s = μ * s + 2`,
`h_c s = c * s + 2` and `k ≥ 1`. For every `r ∈ ℚ`: if `h^[k] 1 = r`, then `1 ≤ d ≤ k`; if
`k = d`, then `h^[k] 1 = r` exactly when `m.coeff i = 2` for `1 ≤ i < k` and `m.coeff 0 = 2 - r`;
if `k = d + 1`, then `h^[k] 1 = r` exactly when, for some `c ∈ ℚ`, `m.coeff i = h_c^[k - 1 - i] 1`
for `i < k` and `r = h_c^[k] 1`. The number `h^[k] 1` is `a / b` with `a` even and `b` odd
integers exactly when `μ` is such a number, or `k = d`, `m.coeff i = 2` for `1 ≤ i < k` and
`m.coeff 0` is such a number, or `k = d + 1` and `m.coeff i = h_c^[k - 1 - i] 1` for `i < k` with
`c` such a number. -/
theorem iterate_two_adic_iff_shape {K : Type*} [Field K] [CharZero K] {μ : K} {k : ℕ}
    (hk : 1 ≤ k) :
    (∀ r : ℚ,
        ((fun s : K => μ * s + 2)^[k] 1 = (r : K) →
          1 ≤ (minpoly ℚ μ).natDegree ∧ (minpoly ℚ μ).natDegree ≤ k) ∧
        (k = (minpoly ℚ μ).natDegree →
          ((fun s : K => μ * s + 2)^[k] 1 = (r : K) ↔
            (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧
              (minpoly ℚ μ).coeff 0 = 2 - r)) ∧
        (k = (minpoly ℚ μ).natDegree + 1 →
          ((fun s : K => μ * s + 2)^[k] 1 = (r : K) ↔
            ∃ c : ℚ, (∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1) ∧
              r = (fun s : ℚ => c * s + 2)^[k] 1))) ∧
    ((∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * (fun s : K => μ * s + 2)^[k] 1 = (a : K)) ↔
      (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : K) * μ = (a : K)) ∨
      (k = (minpoly ℚ μ).natDegree ∧
        (∀ i, 1 ≤ i → i < k → (minpoly ℚ μ).coeff i = 2) ∧
        ∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * (minpoly ℚ μ).coeff 0 = (a : ℚ)) ∨
      (k = (minpoly ℚ μ).natDegree + 1 ∧ ∃ c : ℚ,
        (∃ a b : ℤ, Even a ∧ Odd b ∧ (b : ℚ) * c = (a : ℚ)) ∧
        ∀ i < k, (minpoly ℚ μ).coeff i = (fun s : ℚ => c * s + 2)^[k - 1 - i] 1)) := by
  refine ⟨fun r => ⟨fun h => ?_, fun hkd => ⟨shape_eq_of_value hk hkd, ?_⟩,
    fun hkd => ⟨shape_succ_of_value hk hkd, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, hd1, hdk⟩ := minpoly_dvd_of_value hk h
    exact ⟨hd1, hdk⟩
  · rintro ⟨hc, h0⟩
    rw [value_eq hk hkd hc, h0, sub_sub_cancel]
  · rintro ⟨c, hc, rfl⟩
    exact value_succ c hkd hc
  · rintro ⟨a, b, ha, hb, h⟩
    have hb0 : (b : K) ≠ 0 := by
      have : b ≠ 0 := by rintro rfl; exact Int.not_even_iff_odd.mpr hb ⟨0, rfl⟩
      exact_mod_cast this
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    set r : ℚ := (a : ℚ) / b with hr
    have hu : (fun s : K => μ * s + 2)^[k] 1 = (r : K) := by
      rw [hr]
      push_cast
      rw [eq_div_iff hb0, mul_comm, h]
    have hWb : (b : K) * aeval μ (W k) = a := by rw [aeval_W]; exact h
    obtain ⟨-, -, hd1, hdk⟩ := minpoly_dvd_of_value hk hu
    rcases Nat.lt_or_ge (minpoly ℚ μ).natDegree 2 with hd | hd
    · -- `d = 1`: `μ` is rational
      obtain ⟨x, hx⟩ := (minpoly.natDegree_eq_one_iff (A := ℚ) (x := μ)).mp (by omega)
      have hux : (fun s : K => μ * s + 2)^[k] 1 =
          (((fun s : ℚ => x * s + 2)^[k] 1 : ℚ) : K) := by
        rw [← aeval_W, ← aeval_W, ← hx, aeval_algebraMap_apply, eq_ratCast]
      rw [hux] at h
      have hQ : (b : ℚ) * (fun s : ℚ => x * s + 2)^[k] 1 = a := by exact_mod_cast h
      obtain ⟨a', b', ha', hb', hx'⟩ := two_adic_of_iterate ha hb hQ
      refine Or.inl ⟨a', b', ha', hb', ?_⟩
      rw [← hx, eq_ratCast]
      exact_mod_cast hx'
    · have hkd : k ≤ (minpoly ℚ μ).natDegree + 1 := le_natDegree_add_one hk ha hb hWb hd
      rcases (show k = (minpoly ℚ μ).natDegree ∨ k = (minpoly ℚ μ).natDegree + 1 by omega)
        with hkd | hkd
      · -- `k = d`: `m = W k - r`
        obtain ⟨hcoeff, h0⟩ := shape_eq_of_value hk hkd hu
        refine Or.inr (Or.inl ⟨hkd, hcoeff, 2 * b - a, b, (even_two_mul b).sub ha, hb, ?_⟩)
        rw [h0, hr]
        push_cast
        field_simp
      · -- `k = d + 1`: `(X - c) * m = W k - r`
        obtain ⟨c, hshape, hrc⟩ := shape_succ_of_value hk hkd hu
        have hQ : (b : ℚ) * (fun s : ℚ => c * s + 2)^[k] 1 = a := by
          rw [← hrc, hr]
          field_simp
        exact Or.inr (Or.inr ⟨hkd, c, two_adic_of_iterate ha hb hQ, hshape⟩)
  · rintro (⟨a, b, ha, hb, h⟩ | ⟨hkd, hc, a, b, ha, hb, h⟩ | ⟨hkd, c, ⟨a, b, ha, hb, h⟩, hc⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact two_adic_iterate ha hb h j
    · refine ⟨2 * b - a, b, (even_two_mul b).sub ha, hb, ?_⟩
      rw [value_eq hk hkd hc]
      have h' : ((b : ℚ) : K) * (((minpoly ℚ μ).coeff 0 : ℚ) : K) = ((a : ℚ) : K) := by
        rw [← Rat.cast_mul, h]
      push_cast at h' ⊢
      linear_combination -h'
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨a', b', ha', hb', h'⟩ := two_adic_iterate ha hb h j
      refine ⟨a', b', ha', hb', ?_⟩
      rw [value_succ c hkd hc]
      exact_mod_cast h'

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape
