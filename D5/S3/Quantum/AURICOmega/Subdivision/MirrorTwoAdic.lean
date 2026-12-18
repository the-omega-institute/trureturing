/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real lam such that, when lam > 0, every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q and n steps of the mirror-line reading, with h(s) = s / lam + 2, c(s) = 2 / (s + 1), u_k = h^k(1) and d the degree of the minimal polynomial of 1 / lam over Q: the n-th point of the orbit of q is 2 exactly when 4 (-2)^n (q - 1) = q + 2; it is 1 exactly when q = 1, or lam > 0 and q = c^j(u_k) for some j + k <= n with k = d or k = d + 1; and for lam > 0 every rational u_k with k >= 1 has k = d or k = d + 1; the proof reads the starts as backward readings of words, uses the invariant s Q(1 / lam) = 2 P(1 / lam) with integer polynomials P, Q of odd constant term, preserved by h and c and forcing h(s) to be irrational, and restricts k through the frozen two-adic shape of h^k(1). -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
and `t ≤ 2` to `2 / t - 1`. Write `μ = lam⁻¹`, `h s = μ * s + 2`, `c s = 2 / (s + 1)` and
`u k = h^[k] 1`, and let `d` be the degree of `minpoly ℚ μ`. The hypothesis `H` says that every
`T ∈ ℤ[X]` with `T(μ) = 0` has an even linear coefficient.

`mirrorStep_iterate_eq_iff_of_linear_coeff_even`: if `H` holds whenever `lam > 0`, then
(i) a rational start `q` is at `2` after `n` steps exactly when `4 * (-2) ^ n * (q - 1) = q + 2`;
(ii) it is at `1` after `n` steps exactly when `q = 1`, or `lam > 0` and `q = c^[j] (u k)` for
some `j + k ≤ n` with `k = d` or `k = d + 1`; (iii) if `lam > 0`, every `k ≥ 1` with `u k`
rational is `d` or `d + 1`.

Readings of words. By the frozen `MirrorBackwardWords.mirrorStep_iterate_eq_back`, the starts at
`x ∈ {1, 2}` after `n` steps are the backward readings `back μ x l` of the admissible words `l` of
length `n` (`lam > 0`, or no corner step). It is used in the forward direction of (i), the forward
direction of (ii) and the third alternative of the backward direction of (ii); the backward
direction of (i) uses only `MirrorLineAddress.iterate_eq_two`. The word `false^j ++ true^k` reads
`c^[j] (h^[k] x)`.

The invariant. Applied to `X * T`, `H` gives that such `T` also have an even constant term, so
`Q(μ) ≠ 0` whenever `Q(0)` is odd. `Inv μ s` says that `s * Q(μ) = 2 * P(μ)` for some
`P, Q ∈ ℤ[X]` with odd constant terms. It holds at `2`, it is preserved by `c` (pair
`(Q, Q + 2 P)`) and by `h` (pair `(X P + Q, Q)`), and `Inv μ s` forces `h s ∉ ℚ`: from
`h s = r` with `r - 2 = m / n` reduced, `2 n X P - m Q` vanishes at `μ`, so `m = 2 m'`, then
`n X P - m' Q` vanishes at `μ`, so `m'` is even and `H` makes `n` even. For `k ≥ 1`,
`u k = R(μ)` with `R` the first component of the frozen `backPair (true^k) (1, 2)`, whose
constant term is `2` (`back_eq_backPair`), so `Inv μ (c (u k))` with the pair `(1, R + 1)`.

Classification. Under `H`, by induction on the word: every reading from `2` satisfies `Inv` and,
when rational, equals `c^[|l|] 2`; every reading from `1` is some `u k` with `k ≤ |l|`, or
satisfies `Inv` and, when rational, equals `c^[j] (u k)` with `j + k ≤ |l|`. A rational
`c^[n] 2` reaches `2` under `mirrorStep 0`, so the frozen `mirrorStep_hits_iff` puts it on the
trivial list. The point `1` is fixed, and `2` is reached at most once since `mirrorStep lam 2 = 0`
and the frozen `iterate_nonpos` keeps the orbit at most `0`; so the step count of the relation is
`n`. This gives (i) and (ii) without the restriction of `k`.

Degree restriction. For `k ≥ 1` and `u k = a / b` in lowest terms, `b R - a` vanishes at `μ` and
has constant term `2 b - a`, so `H` applied to `X * (b R - a)` makes `a` even and `b` odd. The
frozen `MirrorIterateShape.iterate_two_adic_iff_shape` then gives `μ = a' / b'` with `a'` even and
`b'` odd, which `H` applied to `b' X - a'` excludes, or `k = d`, or `k = d + 1`. This is (iii).
In (ii), `k = 0` gives `c^[j] 1 = 1`, and for `k ≥ 1` a rational `c^[j] (u k)` makes `u k`
rational, since `c s = r` gives `s = 2 / r - 1`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorBackwardWords
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorIterateShape

/-! ### Words and orbits -/

/-- The word `false^j ++ true^k` reads `c^[j] (h^[k] ρ)` with `h s = w * s + 2` and
`c s = 2 / (s + 1)`. -/
private theorem back_replicate {F : Type*} [Field F] (w ρ : F) (j k : ℕ) :
    back w ρ (List.replicate j false ++ List.replicate k true) =
      (fun s : F => 2 / (s + 1))^[j] ((fun s : F => w * s + 2)^[k] ρ) := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Function.iterate_zero, id]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, back, ih, Function.iterate_succ_apply']
      ring
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, back, ih, Function.iterate_succ_apply', add_comm]

/-- `1` is a fixed point of `mirrorStep lam`, for every `lam`. -/
private theorem iterate_one (lam : ℝ) (n : ℕ) : (mirrorStep lam)^[n] 1 = 1 :=
  Function.iterate_fixed (by norm_num [mirrorStep]) n

/-- `2` is reached at most once: `mirrorStep lam 2 = 0`, and the orbit then stays at most `0`. -/
private theorem eq_of_iterate_eq_two {lam t : ℝ} {n k : ℕ} (hn : (mirrorStep lam)^[n] t = 2)
    (hk : (mirrorStep lam)^[k] t = 2) : n = k := by
  have key : ∀ a b : ℕ, (mirrorStep lam)^[a] t = 2 → (mirrorStep lam)^[b] t = 2 → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [show a + d + 1 = d + (1 + a) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, ha, Function.iterate_one] at hb
    have h0 : mirrorStep lam 2 = 0 := by norm_num [mirrorStep]
    have := iterate_nonpos lam (u := mirrorStep lam 2) h0.le d
    linarith
  rcases lt_trichotomy n k with h | h | h
  · exact absurd h (key n k hn hk)
  · exact h
  · exact absurd h (key k n hk hn)

/-! ### Parity facts at `μ` -/

/-- Under `H`, an integer polynomial vanishing at `μ` has an even constant term. -/
private theorem even_coeff_zero {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    {T : ℤ[X]} (hT : aeval μ T = 0) : Even (T.coeff 0) := by
  have h := hH (X * T) (by rw [map_mul, aeval_X, hT, mul_zero])
  have hc : (X * T).coeff 1 = T.coeff 0 := coeff_X_mul T 0
  rwa [hc] at h

/-- Under `H`, an integer polynomial with odd constant term does not vanish at `μ`. -/
private theorem aeval_ne_zero {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    {Q : ℤ[X]} (hQ : Odd (Q.coeff 0)) : aeval μ Q ≠ 0 := fun h =>
  Int.not_even_iff_odd.mpr hQ (even_coeff_zero hH h)

/-- An even product with an odd factor has an even other factor. -/
private theorem even_of_even_mul {a b : ℤ} (h : Even (a * b)) (hb : Odd b) : Even a :=
  (Int.even_mul.mp h).resolve_right (Int.not_even_iff_odd.mpr hb)

/-! ### The invariant -/

/-- `s * Q(μ) = 2 * P(μ)` for integer polynomials `P`, `Q` with odd constant terms. -/
private def Inv (μ s : ℝ) : Prop :=
  ∃ P Q : ℤ[X], Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧ s * aeval μ Q = 2 * aeval μ P

private theorem inv_two (μ : ℝ) : Inv μ 2 :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- The step `c`: the pair `(Q, Q + 2 P)`; it also gives `s + 1 ≠ 0`. -/
private theorem inv_c {μ s : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    (hs : Inv μ s) : s + 1 ≠ 0 ∧ Inv μ (2 / (s + 1)) := by
  obtain ⟨P, Q, hP, hQ, hsQ⟩ := hs
  have hodd : Odd ((Q + C 2 * P).coeff 0) := by
    rw [coeff_add, coeff_C_mul]; exact hQ.add_even (even_two_mul _)
  have hev : aeval μ (Q + C 2 * P) = (s + 1) * aeval μ Q := by
    simp only [map_add, map_mul, map_ofNat]
    linear_combination -hsQ
  have hne := aeval_ne_zero hH hodd
  rw [hev] at hne
  have hs1 : s + 1 ≠ 0 := left_ne_zero_of_mul hne
  refine ⟨hs1, Q, Q + C 2 * P, hQ, hodd, ?_⟩
  rw [hev]; field_simp

/-- The step `h`: the pair `(X P + Q, Q)`. -/
private theorem inv_h {μ s : ℝ} (hs : Inv μ s) : Inv μ (μ * s + 2) := by
  obtain ⟨P, Q, hP, hQ, hsQ⟩ := hs
  refine ⟨X * P + Q, Q, by rwa [coeff_add, coeff_X_mul_zero, zero_add], hQ, ?_⟩
  simp only [map_add, map_mul, aeval_X]
  linear_combination μ * hsQ

/-- **Key lemma.** Under `H`, `Inv μ s` forces `h s` to be irrational. -/
private theorem inv_h_ne_rat {μ s : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    (hs : Inv μ s) (r : ℚ) : μ * s + 2 ≠ r := by
  obtain ⟨P, Q, hP, hQ, hsQ⟩ := hs
  intro hr
  set ρ : ℚ := r - 2 with hρ
  have hden : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast ρ.den_nz
  have h1 : μ * s * ρ.den = ρ.num := by
    have : μ * s = (ρ.num : ℝ) / ρ.den := by
      rw [← Rat.cast_def, hρ]; push_cast; linarith
    rw [this]; field_simp
  -- `2 n μ P(μ) = m Q(μ)`
  have key : 2 * (ρ.den : ℝ) * (μ * aeval μ P) = ρ.num * aeval μ Q := by
    linear_combination (-(ρ.den * μ : ℝ)) * hsQ + aeval μ Q * h1
  -- `m` is even
  have hm : Even ρ.num := by
    have hT := even_coeff_zero hH (T := C (2 * (ρ.den : ℤ)) * (X * P) - C ρ.num * Q) (by
      simp only [map_sub, map_mul, aeval_X, eq_intCast, map_ofNat, map_natCast, map_intCast]
      linear_combination key)
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_sub,
      even_neg] at hT
    exact even_of_even_mul hT hQ
  obtain ⟨m', hm'⟩ := hm
  have hT' : aeval μ (C (ρ.den : ℤ) * (X * P) - C m' * Q) = 0 := by
    simp only [map_sub, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    rw [hm', Int.cast_add] at key
    linear_combination key / 2
  -- `m'` is even
  have hm'e : Even m' := by
    have hT := even_coeff_zero hH hT'
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_sub,
      even_neg] at hT
    exact even_of_even_mul hT hQ
  -- `n` is even
  have hn : Even (ρ.den : ℤ) := by
    have hT := hH _ hT'
    have hc : (X * P).coeff 1 = P.coeff 0 := coeff_X_mul P 0
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, hc] at hT
    have h2 : Even ((ρ.den : ℤ) * P.coeff 0) := by
      simpa using hT.add (hm'e.mul_right (Q.coeff 1))
    exact even_of_even_mul h2 hP
  have hm2 : 2 ∣ ρ.num.natAbs := by
    rw [← even_iff_two_dvd, Int.natAbs_even, hm']; exact hm'e.add hm'e
  have hn2 : 2 ∣ ρ.den := by
    rw [← even_iff_two_dvd, ← Int.even_coe_nat]; exact hn
  have := Nat.dvd_gcd hm2 hn2
  rw [Nat.Coprime.gcd_eq_one ρ.reduced] at this
  omega

/-- For `k ≥ 1`, `u k = R(μ)` with `R ∈ ℤ[X]` of constant term `2`: `R` is the first component of
the frozen `backPair (true^k) (1, 2)`, whose second component stays `2`. -/
private theorem iterate_eq_aeval (μ : ℝ) (k : ℕ) :
    ∃ R : ℤ[X], R.coeff 0 = 2 ∧ (fun s : ℝ => μ * s + 2)^[k + 1] 1 = aeval μ R := by
  have h2 : ∀ l : List Bool, (∀ b ∈ l, b = true) →
      (backPair l ((1 : ℤ[X]), (2 : ℤ[X]))).2 = 2 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons b l ih =>
      obtain rfl := hl b List.mem_cons_self
      simp only [backPair]
      exact ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
  have hrep : ∀ m : ℕ, ∀ b ∈ List.replicate m true, b = true :=
    fun m b hb => List.eq_of_mem_replicate hb
  have hback := back_eq_backPair (w := μ) (P := (1 : ℤ[X])) (Q := (2 : ℤ[X]))
    (l := List.replicate (k + 1) true) fun l' hl' _ => by
      rw [h2 l' fun b hb => hrep _ b (hl'.subset hb), map_ofNat]; norm_num
  set R := (backPair (List.replicate (k + 1) true) ((1 : ℤ[X]), (2 : ℤ[X]))).1 with hR
  have hR0 : R.coeff 0 = 2 := by
    rw [hR, List.replicate_succ]
    simp only [backPair]
    rw [h2 _ (hrep k)]
    simp
  rw [h2 _ (hrep _)] at hback
  refine ⟨R, hR0, ?_⟩
  have hw := back_replicate μ 1 0 (k + 1)
  simp only [List.replicate_zero, List.nil_append, Function.iterate_zero, id] at hw
  have hseed : (2 * aeval μ (1 : ℤ[X]) / aeval μ (2 : ℤ[X]) : ℝ) = 1 := by
    rw [map_one, map_ofNat]; norm_num
  rw [hseed, hw, map_ofNat] at hback
  rw [hback]; ring

/-- For `k ≥ 1`, `Inv μ (c (u k))` with the pair `(1, R + 1)`, `R` as in `iterate_eq_aeval`. -/
private theorem inv_c_iterate {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    (k : ℕ) : Inv μ (2 / ((fun s : ℝ => μ * s + 2)^[k + 1] 1 + 1)) := by
  obtain ⟨R, hR0, hu⟩ := iterate_eq_aeval μ k
  have hodd : Odd ((R + 1).coeff 0) := by
    rw [coeff_add, hR0, coeff_one_zero]; decide
  have hne := aeval_ne_zero hH hodd
  rw [map_add, map_one] at hne
  refine ⟨1, R + 1, by simp, hodd, ?_⟩
  rw [map_add, map_one, hu, mul_one]
  field_simp

/-- **Degree restriction.** Under `H`, a rational `u k` with `k ≥ 1` has `k = d` or `k = d + 1`:
`u k = a / b` in lowest terms has `a` even and `b` odd, and the frozen
`iterate_two_adic_iff_shape` leaves the two shapes once `H` excludes `μ = a' / b'` with `a'` even
and `b'` odd. -/
private theorem k_eq_deg {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) {k : ℕ}
    (hk : 1 ≤ k) {r : ℚ} (hr : (fun s : ℝ => μ * s + 2)^[k] 1 = r) :
    k = (minpoly ℚ μ).natDegree ∨ k = (minpoly ℚ μ).natDegree + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨R, hR0, hu⟩ := iterate_eq_aeval μ k
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hrr : (r.den : ℝ) * (fun s : ℝ => μ * s + 2)^[k + 1] 1 = r.num := by
    rw [hr, ← Rat.num_div_den r]; push_cast; field_simp
    rw [Rat.num_div_den]
  -- `a` is even
  have ha : Even r.num := by
    have hT : aeval μ (C (r.den : ℤ) * R - C r.num) = 0 := by
      simp only [map_sub, map_mul, eq_intCast, map_intCast, map_natCast, ← hu]
      linarith
    have h0 := even_coeff_zero hH hT
    rw [coeff_sub, coeff_C_mul, hR0, coeff_C_zero] at h0
    simpa using (even_two.mul_left (r.den : ℤ)).sub h0
  -- `b` is odd
  have hb : Odd (r.den : ℤ) := by
    rcases Int.even_or_odd (r.den : ℤ) with hb | hb
    · exfalso
      have h2n : 2 ∣ r.num.natAbs := by
        rw [← even_iff_two_dvd, Int.natAbs_even]; exact ha
      have h2d : 2 ∣ r.den := by rw [← even_iff_two_dvd, ← Int.even_coe_nat]; exact hb
      have := Nat.dvd_gcd h2n h2d
      rw [Nat.Coprime.gcd_eq_one r.reduced] at this
      omega
    · exact hb
  rcases (iterate_two_adic_iff_shape (K := ℝ) (μ := μ) hk).2.1
      ⟨r.num, r.den, ha, hb, by exact_mod_cast hrr⟩ with ⟨a, b, -, hb', hμ⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · -- `H` on `b X - a`, whose linear coefficient `b` is odd
    exfalso
    have hT : aeval μ (C b * X - C a) = 0 := by
      simp only [map_sub, map_mul, eq_intCast, map_intCast, aeval_X]
      rw [hμ]; ring
    have := hH _ hT
    rw [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, mul_one,
      sub_zero] at this
    exact Int.not_even_iff_odd.mpr hb' this
  · exact Or.inl h
  · exact Or.inr h

/-! ### Readings under `H` -/

/-- From the seed `2`, every reading satisfies `Inv` and, when rational, equals `c^[|l|] 2`. -/
private theorem back_two {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) :
    ∀ l : List Bool, Inv μ (back μ 2 l) ∧
      ∀ r : ℚ, back μ 2 l = r → back μ 2 l = (fun s : ℝ => 2 / (s + 1))^[l.length] 2
  | [] => ⟨inv_two μ, fun _ _ => rfl⟩
  | true :: l => by
    obtain ⟨hinv, -⟩ := back_two hH l
    rw [back, add_comm]
    exact ⟨inv_h hinv, fun r hr => absurd hr (inv_h_ne_rat hH hinv r)⟩
  | false :: l => by
    obtain ⟨hinv, hrat⟩ := back_two hH l
    obtain ⟨hs1, hcinv⟩ := inv_c hH hinv
    rw [back, add_comm 1, List.length_cons, Function.iterate_succ_apply']
    refine ⟨hcinv, fun r hr => ?_⟩
    have hr0 : (r : ℝ) ≠ 0 := by rw [← hr]; exact div_ne_zero two_ne_zero hs1
    rw [hrat (2 / r - 1) (by push_cast; rw [← hr]; field_simp; ring)]

/-- From the seed `1`, every reading is some `u k` with `k ≤ |l|`, or satisfies `Inv` and, when
rational, equals `c^[j] (u k)` with `j + k ≤ |l|`. -/
private theorem back_one {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) :
    ∀ l : List Bool,
      (∃ k ≤ l.length, back μ 1 l = (fun s : ℝ => μ * s + 2)^[k] 1) ∨
      (Inv μ (back μ 1 l) ∧ ∀ r : ℚ, back μ 1 l = r → ∃ j k : ℕ, j + k ≤ l.length ∧
        back μ 1 l = (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => μ * s + 2)^[k] 1))
  | [] => Or.inl ⟨0, le_rfl, rfl⟩
  | true :: l => by
    rw [back, add_comm, List.length_cons]
    rcases back_one hH l with ⟨k, hk, hb⟩ | ⟨hinv, -⟩
    · exact Or.inl ⟨k + 1, by omega, by rw [hb, Function.iterate_succ_apply']⟩
    · exact Or.inr ⟨inv_h hinv, fun r hr => absurd hr (inv_h_ne_rat hH hinv r)⟩
  | false :: l => by
    rw [back, add_comm 1, List.length_cons]
    rcases back_one hH l with ⟨k, hk, hb⟩ | ⟨hinv, hrat⟩
    · rcases k with _ | k
      · exact Or.inl ⟨0, by omega, by rw [hb]; norm_num⟩
      · refine Or.inr ⟨by rw [hb]; exact inv_c_iterate hH k, fun _ _ => ⟨1, k + 1, by omega, ?_⟩⟩
        rw [hb]; rfl
    · obtain ⟨hs1, hcinv⟩ := inv_c hH hinv
      refine Or.inr ⟨hcinv, fun r hr => ?_⟩
      have hr0 : (r : ℝ) ≠ 0 := by rw [← hr]; exact div_ne_zero two_ne_zero hs1
      obtain ⟨j, k, hjk, hv⟩ := hrat (2 / r - 1) (by push_cast; rw [← hr]; field_simp; ring)
      exact ⟨j + 1, k, by omega, by rw [hv, Function.iterate_succ_apply']⟩

/-! ### The classification -/

/-- The classification without the restriction of `k`. -/
private theorem iterate_eq_iff_unrestricted {lam : ℝ}
    (H : 0 < lam → ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) (q : ℚ) (n : ℕ) :
    ((mirrorStep lam)^[n] (q : ℝ) = 2 ↔ 4 * (-2) ^ n * (q - 1) = q + 2) ∧
    ((mirrorStep lam)^[n] (q : ℝ) = 1 ↔
      q = 1 ∨ 0 < lam ∧ ∃ j k : ℕ, j + k ≤ n ∧ (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)) := by
  refine ⟨⟨fun hq2 => ?_, fun h => iterate_eq_two lam n q (by exact_mod_cast h)⟩,
    ⟨fun hq1 => ?_, ?_⟩⟩
  · -- arrival at `2`: `q` is on the trivial list, and the step count is `n`
    have htriv : q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
      rcases le_or_gt lam 0 with h0 | h0
      · exact (mirrorStep_hits_iff (Or.inl h0) q).mp ⟨n, Or.inr hq2⟩
      · obtain ⟨l, hlen, -, ht⟩ :=
          (mirrorStep_iterate_eq_back (lam := lam) zero_le_two (q : ℝ) n).2
            (Or.inl two_ne_zero) hq2
        have hc := (back_two (H h0) l).2 q ht.symm
        rw [hlen] at hc
        have h0n := (mirrorStep_iterate_eq_back (lam := 0) zero_le_two (q : ℝ) n).1
          ⟨List.replicate n false, List.length_replicate, Or.inr (by simp), by
            rw [ht, hc]
            have := back_replicate (0 : ℝ)⁻¹ 2 n 0
            simp only [List.replicate_zero, List.append_nil, Function.iterate_zero, id] at this
            rw [this]⟩
        exact (mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q).mp ⟨n, Or.inr h0n⟩
    rcases htriv with rfl | ⟨k, hk⟩
    · rw [Rat.cast_one, iterate_one] at hq2
      norm_num at hq2
    · have hk2 := iterate_eq_two lam k q (by exact_mod_cast hk)
      rw [eq_of_iterate_eq_two hq2 hk2]
      exact hk
  · -- arrival at `1`: the classification of readings from `1`
    obtain ⟨l, hlen, hadm, ht⟩ :=
      (mirrorStep_iterate_eq_back (lam := lam) zero_le_one (q : ℝ) n).2 (Or.inl one_ne_zero) hq1
    rcases le_or_gt lam 0 with h0 | h0
    · have hl : true ∉ l := hadm.resolve_left (not_lt.mpr h0)
      have hone : ∀ m : List Bool, true ∉ m → back lam⁻¹ 1 m = 1 := by
        intro m hm
        induction m with
        | nil => rfl
        | cons b m ih =>
          cases b with
          | true => simp at hm
          | false =>
            rw [back, ih fun h => hm (List.mem_cons_of_mem _ h)]
            norm_num
      left
      exact_mod_cast ht.trans (hone l hl)
    · right
      refine ⟨h0, ?_⟩
      rcases back_one (H h0) l with ⟨k, hk, hb⟩ | ⟨-, hrat⟩
      · exact ⟨0, k, by omega, by rw [ht, hb]; rfl⟩
      · obtain ⟨j, k, hjk, hb⟩ := hrat q ht.symm
        exact ⟨j, k, by omega, ht.trans hb⟩
  · rintro (rfl | ⟨h0, j, k, hjk, hq⟩)
    · rw [Rat.cast_one, iterate_one]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have hjk1 := (mirrorStep_iterate_eq_back (lam := lam) zero_le_one (q : ℝ) (j + k)).1
        ⟨List.replicate j false ++ List.replicate k true, by simp, Or.inl h0,
          by rw [back_replicate]; exact hq⟩
      rw [add_comm, Function.iterate_add_apply, hjk1, iterate_one]

/-- If `c^[j] x` is rational, then so is `x`: `c s = r` gives `s = 2 / r - 1`, also when
`s = -1` and `r = 0`. -/
private theorem rat_of_iterate_c (j : ℕ) (x : ℝ) (r : ℚ)
    (h : (fun s : ℝ => 2 / (s + 1))^[j] x = r) : ∃ r' : ℚ, x = r' := by
  induction j generalizing x r with
  | zero => exact ⟨r, h⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨r', hr'⟩ := ih _ r h
    refine ⟨2 / r' - 1, ?_⟩
    push_cast
    rw [← hr']
    rcases eq_or_ne (x + 1) 0 with hx | hx
    · rw [hx, div_zero, div_zero]; linarith
    · field_simp; ring

/-- **Arrival at `2` and at `1` under the linear-coefficient parity condition.** Let `lam` be a
real number such that, if `lam > 0`, every `T ∈ ℤ[X]` with `T(lam⁻¹) = 0` has an even linear
coefficient, `q` rational and `n` natural; write `h s = lam⁻¹ * s + 2`, `c s = 2 / (s + 1)` and
`d` for the degree of the minimal polynomial of `lam⁻¹` over `ℚ`. After `n` steps of
`mirrorStep lam`, `q` is at `2` exactly when `4 * (-2) ^ n * (q - 1) = q + 2`, and `q` is at `1`
exactly when `q = 1`, or `lam > 0` and `q = c^[j] (h^[k] 1)` for some `j + k ≤ n` with `k = d` or
`k = d + 1`. Moreover, if `lam > 0`, every `k ≥ 1` with `h^[k] 1` rational is `d` or `d + 1`. -/
theorem mirrorStep_iterate_eq_iff_of_linear_coeff_even {lam : ℝ}
    (H : 0 < lam → ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) (q : ℚ) (n : ℕ) :
    ((mirrorStep lam)^[n] (q : ℝ) = 2 ↔ 4 * (-2) ^ n * (q - 1) = q + 2) ∧
    ((mirrorStep lam)^[n] (q : ℝ) = 1 ↔
      q = 1 ∨ 0 < lam ∧ ∃ j k : ℕ, j + k ≤ n ∧
        (k = (minpoly ℚ lam⁻¹).natDegree ∨ k = (minpoly ℚ lam⁻¹).natDegree + 1) ∧ (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)) ∧
    (0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ r : ℚ, (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 = r →
      k = (minpoly ℚ lam⁻¹).natDegree ∨ k = (minpoly ℚ lam⁻¹).natDegree + 1) := by
  obtain ⟨h2, h1⟩ := iterate_eq_iff_unrestricted H q n
  refine ⟨h2, ⟨fun h => ?_, fun h => h1.2 ?_⟩, fun hl k hk r hr => k_eq_deg (H hl) hk hr⟩
  · rcases h1.1 h with h | ⟨hl, j, k, hjk, hq⟩
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · -- `u 0 = 1` and `c 1 = 1`
        left
        have hc1 : ∀ j : ℕ, (fun s : ℝ => 2 / (s + 1))^[j] 1 = 1 := fun j =>
          Function.iterate_fixed (by norm_num) j
        rw [Function.iterate_zero, id, hc1] at hq
        exact_mod_cast hq
      · right
        obtain ⟨r, hr⟩ := rat_of_iterate_c j _ q hq.symm
        exact ⟨hl, j, k, hjk, k_eq_deg (H hl) hk hr, hq⟩
  · rcases h with h | ⟨hl, j, k, hjk, -, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨hl, j, k, hjk, hq⟩

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
