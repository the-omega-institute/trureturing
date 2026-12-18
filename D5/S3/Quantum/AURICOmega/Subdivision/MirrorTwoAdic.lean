/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the mirror line, for lam > 0 and x >= 0 the point c^j(h^k(x)) returns to x after k + j steps, with h(s) = s / lam + 2 and c(s) = 2 / (s + 1); for a real lam such that, when lam > 0, every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q reaches 1 or 2 exactly when q is on the trivial list or lam > 0 and q = c^j(h^k(1)) for some j and k; and with m the minimal polynomial of 1 / lam over Q and d its degree, h^k(1) is rational when k = d and m_i = 2 for 1 <= i < d, or k = d + 1 and m_i = h_a^(d-i)(1) for i <= d with h_a(s) = a s + 2, a rational, while under the parity hypothesis a rational c^j(h^k(1)) with k >= 1 forces d >= 2 and one of these two shapes; the proofs use the invariant s Q(1 / lam) = 2 P(1 / lam) with integer polynomials P, Q of odd constant term, preserved by h and c and forcing h(s) to be irrational, Gauss's lemma with a comparison modulo 2 and 4 of b W_k - a = p S, where h^k(1) = a / b and W_k = X^k + 2 X^(k-1) + ... + 2, and the divisibility of W_k - h^k(1) by m. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. Write
`μ = lam⁻¹`, `h s = μ * s + 2`, `c s = 2 / (s + 1)`, `u k = h^[k] 1`, `m = minpoly ℚ μ` and `d` for
the degree of `m`. The hypothesis `H` says that every `T ∈ ℤ[X]` with `T(μ) = 0` has an even linear
coefficient.

`mirrorStep_iterate_central_iterate_corner`: for `lam > 0` and `x ≥ 0`,
`(mirrorStep lam)^[k + j] (c^[j] (h^[k] x)) = x`.
`mirrorStep_hits_iff_of_linear_coeff_even`: if `H` holds whenever `lam > 0`, a rational start
reaches `1` or `2` exactly when it is on the trivial list, or `lam > 0` and it equals
`c^[j] (u k)` for some `j, k`.
`iterate_rational_iff_shape`: `u k` is rational when `k = d` and `m.coeff i = 2` for `1 ≤ i < d`,
or `k = d + 1` and `m.coeff i = h_a^[d - i] 1` for `i ≤ d` with `h_a s = a * s + 2`, `a ∈ ℚ`; and
under `H`, if `c^[j] (u k)` is rational and `k ≥ 1`, then `d ≥ 2` and one of these two shapes holds.

Orbits. For every multiplier and `y ≥ 0`, `c y ∈ (0, 2]` and `mirrorStep lam' (c y) = y`. For
`lam > 0` and `x ≥ 0`, `h x ≥ 2` and `mirrorStep lam (h x) = x` (at `x = 0`, `h x = 2` and
`mirrorStep lam 2 = 0`).

The invariant. Applied to `X * T`, `H` gives that such `T` also have an even constant term (`F0`),
so `Q(μ) ≠ 0` whenever `Q(0)` is odd. `Inv μ s` says that `s * Q(μ) = 2 * P(μ)` for some
`P, Q ∈ ℤ[X]` with odd constant terms. It holds at `2`, it is preserved by `c` (pair
`(Q, Q + 2 P)`) and by `h` (pair `(X P + Q, Q)`), and `Inv μ s` forces `h s ∉ ℚ`: from
`h s = r` with `r - 2 = m / n` reduced, `2 n X P - m Q` vanishes at `μ`, `F0` gives `m = 2 m'`,
then `n X P - m' Q` vanishes at `μ`, `F0` gives `m'` even and `H` gives `n` even.
With `W 0 = 1`, `W (k + 1) = X * W k + 2`, `u k = W k (μ)`, and for `k ≥ 1` the constant term of
`W k` is `2`, so `Inv μ (c (u k))` with the pair `(1, W k + 1)`.

The classification. The set `U` of the numbers `u k` and of the numbers `s` with `Inv μ s` that are
in `G = {c^[j] 2} ∪ {c^[j] (u k)}` whenever rational contains `1` and `2` and is mapped into itself
by `h` and `c`, so the frozen `mirrorStep_iterate_ne_of_not_mem` puts every rational start
reaching `1` or `2` in `U`. A start `c^[j] 2` reaches `2` under `mirrorStep 0`, and the frozen
`mirrorStep_hits_iff` at the multiplier `0` puts it on the trivial list. Conversely the starts
`c^[j] (u k)` reach `1` by the first theorem at `x = 1`. For `lam ≤ 0` the frozen
`mirrorStep_hits_iff` gives the trivial list.

Rational values. `c x = r` forces `x = -1` or `x = 2 / r - 1`, so `c^[j] (u k)` rational makes
`u k = r` rational. For `k ≥ 1`, `V = W k - r ∈ ℚ[X]` is monic of degree `k` and vanishes at `μ`.
If `u k = a / b` in lowest terms, `T₀ = b W k - a ∈ ℤ[X]` vanishes at `μ`. Let `p` be a primitive
integer polynomial with root `μ` whose image in `ℚ[X]` divides `m` and has degree `d`. By Gauss's
lemma (`IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`), `T₀ = p S` in `ℤ[X]`, and `S` has degree
`f = k - d`. `H` on `p` and on `X p` makes `p₀`, `p₁` even, so `a` is even and `b` is odd. Modulo
`2`, `T₀ ≡ X^k`; additivity of the trailing degree in `(ZMod 2)[X]` makes the coefficients of `S`
of index below `f` even, and `b = p_d s_f` makes the leading coefficient of `p` odd, so `d ≥ 2`.
The linear coefficient of `T₀` is `2 b = p₀ s₁ + p₁ s₀`; if `f ≥ 2` the right side is divisible by
`4`, against `b` odd, so `k ≤ d + 1`. Since `m ∣ V`: if `k = d`, then `V = m`, so `m.coeff i = 2`
for `1 ≤ i < d`; if `k = d + 1`, then `V = m * (X - C a)` for some `a ∈ ℚ`, so `m.coeff d = 1` and
`m.coeff i = a * m.coeff (i + 1) + 2` for `i < d`, that is `m.coeff i = h_a^[d - i] 1`.
Conversely, each shape gives `m = W d - (2 - m.coeff 0)` or
`m * (X - C a) = W (d + 1) - h_a^[d + 1] 1`, and evaluating at `μ` makes `u k` rational.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic

open IntermediateField Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-! ### Orbits -/

/-- The central step: for every multiplier `lam'` and `y ≥ 0`,
`(mirrorStep lam')^[j] (c^[j] y) = y`. -/
private theorem iterate_c_iterate (lam' : ℝ) (j : ℕ) :
    ∀ y : ℝ, 0 ≤ y → (mirrorStep lam')^[j] ((fun s : ℝ => 2 / (s + 1))^[j] y) = y := by
  induction j with
  | zero => intro y _; rfl
  | succ j ih =>
    intro y hy
    have hc : 0 ≤ 2 / (y + 1) := by positivity
    rw [Function.iterate_succ_apply' (mirrorStep lam'), Function.iterate_succ_apply, ih _ hc]
    have hle : ¬ 2 < 2 / (y + 1) := by
      rw [not_lt, div_le_iff₀ (by linarith)]; linarith
    simp only [mirrorStep, hle, ↓reduceIte]
    field_simp
    ring

/-- The corner step: for `lam > 0` and `x ≥ 0`, `h^[k] x ≥ 0` and
`(mirrorStep lam)^[k] (h^[k] x) = x`. -/
private theorem iterate_h_iterate {lam : ℝ} (hpos : 0 < lam) (k : ℕ) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (fun s : ℝ => lam⁻¹ * s + 2)^[k] x ∧
      (mirrorStep lam)^[k] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] x) = x := by
  have hμ : 0 < lam⁻¹ := inv_pos.mpr hpos
  induction k with
  | zero => intro x hx; exact ⟨hx, rfl⟩
  | succ k ih =>
    intro x hx
    have hhx : 0 ≤ lam⁻¹ * x + 2 := by positivity
    obtain ⟨h1, h2⟩ := ih (lam⁻¹ * x + 2) hhx
    rw [Function.iterate_succ_apply' (mirrorStep lam), Function.iterate_succ_apply]
    rw [h2]
    refine ⟨h1, ?_⟩
    unfold mirrorStep
    split_ifs with hgt
    · rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · have h0 : lam⁻¹ * x = 0 := le_antisymm (by linarith) (by positivity)
      have hx0 : x = 0 := (mul_eq_zero.mp h0).resolve_left hμ.ne'
      subst hx0
      norm_num

/-- **Third-alternative points flow back.** For `lam > 0` and `x ≥ 0`, with
`h s = lam⁻¹ * s + 2` and `c s = 2 / (s + 1)`, the point `c^[j] (h^[k] x)` returns to `x` after
`k + j` steps of `mirrorStep lam`. -/
theorem mirrorStep_iterate_central_iterate_corner {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    (j k : ℕ) :
    (mirrorStep lam)^[k + j]
      ((fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] x)) = x := by
  obtain ⟨hu, hit⟩ := iterate_h_iterate hlam k x hx
  rw [Function.iterate_add_apply, iterate_c_iterate lam j _ hu, hit]

/-! ### Parity facts at `μ` -/

/-- `F0`: under `H`, an integer polynomial vanishing at `μ` has an even constant term. -/
private theorem even_coeff_zero {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    {T : ℤ[X]} (hT : aeval μ T = 0) : Even (T.coeff 0) := by
  have h := hH (X * T) (by rw [map_mul, aeval_X, hT, mul_zero])
  have hc : (X * T).coeff 1 = T.coeff 0 := coeff_X_mul T 0
  rwa [hc] at h

/-- `N`: under `H`, an integer polynomial with odd constant term does not vanish at `μ`. -/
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

/-- The integer polynomials `W 0 = 1`, `W (k + 1) = X * W k + C 2`. -/
private noncomputable def W : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => X * W k + C 2

/-- `u k = W k (μ)`. -/
private theorem aeval_W (μ : ℝ) (k : ℕ) :
    aeval μ (W k) = (fun s : ℝ => μ * s + 2)^[k] 1 := by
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

/-- The integer polynomial `T₀ = b * W k - a`. -/
private noncomputable def T0 (a b : ℤ) (k : ℕ) : ℤ[X] := C b * W k - C a

/-- The coefficients of `T₀`. -/
private theorem coeff_T0 (a b : ℤ) (k i : ℕ) :
    (T0 a b k).coeff i = b * (if i = k then 1 else if i < k then 2 else 0) -
      (if i = 0 then a else 0) := by
  simp only [T0, coeff_sub, coeff_C_mul, coeff_W, coeff_C]

/-- For `k ≥ 1` and `b ≠ 0`, `T₀` has degree `k`. -/
private theorem natDegree_T0 {a b : ℤ} {k : ℕ} (hk : 1 ≤ k) (hb : b ≠ 0) :
    (T0 a b k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_T0]
    simp [show i ≠ k by omega, show ¬ i < k by omega, show i ≠ 0 by omega]
  · rw [coeff_T0]
    simp [show k ≠ 0 by omega, hb]

/-- `T₀(μ) = b * W k (μ) - a`. -/
private theorem aeval_T0 (μ : ℝ) (a b : ℤ) (k : ℕ) :
    aeval μ (T0 a b k) = (b : ℝ) * aeval μ (W k) - a := by
  simp [T0]

/-- The rational polynomial `V = W k - r`. -/
private noncomputable def V (k : ℕ) (r : ℚ) : ℚ[X] := (W k).map (Int.castRingHom ℚ) - C r

/-- The coefficients of `V`. -/
private theorem coeff_V (k : ℕ) (r : ℚ) (i : ℕ) :
    (V k r).coeff i = (if i = k then 1 else if i < k then 2 else 0) - (if i = 0 then r else 0) := by
  simp only [V, coeff_sub, coeff_map, coeff_W, coeff_C]
  split_ifs <;> simp

/-- `V(μ) = W k (μ) - r`. -/
private theorem aeval_V (μ : ℝ) (k : ℕ) (r : ℚ) :
    aeval μ (V k r) = aeval μ (W k) - r := by
  rw [V, map_sub, aeval_C, ← algebraMap_int_eq, aeval_map_algebraMap, eq_ratCast]

/-- For `k ≥ 1`, `V` is monic of degree `k`. -/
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

/-- If `V (d + 1) r = m * (X - C a)` with `m` of degree `d`, then `m.coeff i = h_a^[d - i] 1` for
`i ≤ d`, where `h_a s = a * s + 2`. -/
private theorem coeff_of_eq_mul {m : ℚ[X]} {d : ℕ} (hd : m.natDegree = d) {a r : ℚ}
    (h : V (d + 1) r = m * (X - C a)) :
    ∀ i < d + 1, m.coeff i = (fun s : ℚ => a * s + 2)^[d + 1 - 1 - i] 1 := by
  have hc : ∀ i, (V (d + 1) r).coeff (i + 1) = m.coeff i - m.coeff (i + 1) * a := by
    intro i; rw [h, coeff_mul_X_sub_C]
  have key : ∀ n ≤ d, m.coeff (d - n) = (fun s : ℚ => a * s + 2)^[n] 1 := by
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

/-- An algebraic `μ` is a root of a primitive integer polynomial of the degree of `minpoly ℚ μ`
whose image in `ℚ[X]` divides `minpoly ℚ μ`. -/
private theorem exists_primitive {μ : ℝ} (hμ : IsIntegral ℚ μ) :
    ∃ p : ℤ[X], p.IsPrimitive ∧ aeval μ p = 0 ∧ p.natDegree = (minpoly ℚ μ).natDegree ∧
      p.map (Int.castRingHom ℚ) ∣ minpoly ℚ μ := by
  set g := minpoly ℚ μ with hg
  obtain ⟨β, hβ, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  set N := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g with hNdef
  have hg0 : g ≠ 0 := minpoly.ne_zero hμ
  have hβ0 : (β : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hβ
  have hNaeval : aeval μ N = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ g (minpoly.aeval ℚ μ)
  have hN0 : N ≠ 0 := by
    rw [hNdef, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hg0
  have hNmap : N.map (Int.castRingHom ℚ) = C (β : ℚ) * g := by
    rw [← algebraMap_int_eq, hN, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hcont : N.content ≠ 0 := by
    rw [Ne, content_eq_zero_iff]; exact hN0
  have hNeq := eq_C_content_mul_primPart N
  refine ⟨N.primPart, isPrimitive_primPart N, ?_, ?_, ?_⟩
  · have h := hNaeval
    rw [hNeq, map_mul, aeval_C] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (by simpa using h) hcont
    · exact h
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective
      (RingHom.injective_int (Int.castRingHom ℚ)) N,
      hNmap, natDegree_C_mul hβ0]
  · have h1 : N.primPart.map (Int.castRingHom ℚ) ∣ N.map (Int.castRingHom ℚ) :=
      Polynomial.map_dvd _ ⟨C N.content, by rw [mul_comm]; exact hNeq⟩
    rw [hNmap, dvd_C_mul hβ0] at h1
    exact h1

/-- Under `H` at `μ`, if `W k (μ) = r` is rational with `k ≥ 1`, then `μ` is algebraic, its
degree `d` is at least `2`, and `k = d` or `k = d + 1`. -/
private theorem degree_aux {μ : ℝ} (H : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) {k : ℕ}
    (hk : 1 ≤ k) {r : ℚ} (hr : aeval μ (W k) = (r : ℝ)) :
    IsIntegral ℚ μ ∧ 2 ≤ (minpoly ℚ μ).natDegree ∧
      (k = (minpoly ℚ μ).natDegree ∨ k = (minpoly ℚ μ).natDegree + 1) := by
  set a : ℤ := r.num with ha_def
  set b : ℤ := (r.den : ℤ) with hb_def
  have hb0 : b ≠ 0 := by simp [b]
  have hab : IsCoprime a b := Rat.isCoprime_num_den r
  set T := T0 a b k with hTdef
  have hTμ : aeval μ T = 0 := by
    rw [hTdef, aeval_T0, hr, Rat.cast_def]
    have : (r.den : ℝ) ≠ 0 := by simp
    simp only [b, a, Int.cast_natCast]
    field_simp
    ring
  have hTdeg : T.natDegree = k := natDegree_T0 hk hb0
  have hT0 : T ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hTdeg; omega
  have hTmap : aeval μ (T.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]; exact hTμ
  have hint : IsIntegral ℚ μ :=
    (show IsAlgebraic ℚ μ from ⟨_, (Polynomial.map_ne_zero_iff
      (RingHom.injective_int _)).mpr hT0, hTmap⟩).isIntegral
  refine ⟨hint, ?_⟩
  obtain ⟨p, hpprim, hpμ, hpdeg, hpdvd⟩ := exists_primitive hint
  set d := (minpoly ℚ μ).natDegree
  have hgdvd : minpoly ℚ μ ∣ T.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ μ hTmap
  rw [algebraMap_int_eq] at hgdvd
  have hpT : p ∣ T :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p T hpprim).mpr (hpdvd.trans hgdvd)
  obtain ⟨S, hS⟩ := hpT
  have hp0 : p ≠ 0 := by rintro rfl; simp at hS; exact hT0 hS
  have hS0 : S ≠ 0 := by rintro rfl; simp at hS; exact hT0 hS
  have hdeg : k = d + S.natDegree := by
    rw [← hTdeg, hS, natDegree_mul hp0 hS0, hpdeg]
  -- parity of the coefficients of `p`
  have hpc1 : Even (p.coeff 1) := H p hpμ
  have hpc0 : Even (p.coeff 0) := by
    have := H (X * p) (by simp [hpμ])
    simpa [coeff_X_mul] using this
  -- constant coefficient: `a` is even, so `b` is odd
  have hTc0 : T.coeff 0 = b * 2 - a := by
    rw [hTdef, coeff_T0]
    simp [show (0 : ℕ) ≠ k by omega, show 0 < k by omega]
  have ha2 : (2 : ℤ) ∣ a := by
    obtain ⟨x, hx⟩ := hpc0
    have h := hTc0
    rw [hS, mul_coeff_zero, hx] at h
    exact ⟨b - x * S.coeff 0, by linarith⟩
  have hb2 : ¬ (2 : ℤ) ∣ b := by
    intro h
    have := hab.isUnit_of_dvd' ha2 h
    norm_num [Int.isUnit_iff] at this
  have hbodd : Odd b := Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  have haeven : Even a := even_iff_two_dvd.mpr ha2
  -- reduction modulo 2
  set φ := Int.castRingHom (ZMod 2)
  have hbφ : ((b : ℤ) : ZMod 2) = 1 := (ZMod.intCast_eq_one_iff_odd).mpr hbodd
  have haφ : ((a : ℤ) : ZMod 2) = 0 := (ZMod.intCast_eq_zero_iff_even).mpr haeven
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hTφ : T.map φ = X ^ k := by
    ext i
    rw [coeff_map, hTdef, coeff_T0, coeff_X_pow]
    by_cases hik : i = k
    · subst hik
      simp [φ, show i ≠ 0 by omega, hbφ]
    · by_cases hlt : i < k
      · by_cases hi0 : i = 0
        · simp [φ, hi0, hbφ, haφ, h2]
        · simp [φ, hik, hlt, hi0, h2]
      · simp [φ, hik, hlt, show i ≠ 0 by omega]
  have hprod : p.map φ * S.map φ = X ^ k := by
    rw [← Polynomial.map_mul, ← hS, hTφ]
  have hXk : (X ^ k : (ZMod 2)[X]) ≠ 0 := pow_ne_zero k X_ne_zero
  have hpφ0 : p.map φ ≠ 0 := left_ne_zero_of_mul (hprod ▸ hXk)
  have hSφ0 : S.map φ ≠ 0 := right_ne_zero_of_mul (hprod ▸ hXk)
  have htr := natTrailingDegree_mul hpφ0 hSφ0
  rw [hprod, natTrailingDegree_X_pow] at htr
  have htr1 := natTrailingDegree_le_natDegree (p.map φ)
  have hpd : (p.map φ).natDegree ≤ d := hpdeg ▸ natDegree_map_le
  have hSeven : ∀ j, j < S.natDegree → Even (S.coeff j) := by
    intro j hj
    have := coeff_eq_zero_of_lt_natTrailingDegree (p := S.map φ) (n := j) (by omega)
    rw [coeff_map] at this
    exact (ZMod.intCast_eq_zero_iff_even).mp (by simpa [φ] using this)
  -- the degree of `S` is at most `1`
  have hf : S.natDegree ≤ 1 := by
    by_contra hf
    have hf2 : 2 ≤ S.natDegree := by omega
    obtain ⟨y0, hy0⟩ := hSeven 0 (by omega)
    obtain ⟨y1, hy1⟩ := hSeven 1 (by omega)
    obtain ⟨x0, hx0⟩ := hpc0
    obtain ⟨x1, hx1⟩ := hpc1
    have hTc1 : T.coeff 1 = b * 2 := by
      rw [hTdef, coeff_T0]
      simp [show (1 : ℕ) ≠ k by omega, show 1 < k by omega]
    rw [hS, mul_coeff_one, hx0, hx1, hy0, hy1] at hTc1
    apply hb2
    refine ⟨x0 * y1 + x1 * y0, ?_⟩
    have : 2 * b = 2 * (2 * (x0 * y1 + x1 * y0)) := by linear_combination -hTc1
    exact mul_left_cancel₀ two_ne_zero this
  -- leading coefficients: `b = p_d s_f` is odd
  have hlcT : T.leadingCoeff = b := by
    rw [Polynomial.leadingCoeff, hTdeg, hTdef, coeff_T0]
    simp [show k ≠ 0 by omega]
  rw [hS, leadingCoeff_mul] at hlcT
  have hlcodd : Odd (p.leadingCoeff * S.leadingCoeff) := hlcT ▸ hbodd
  have hplc : Odd p.leadingCoeff := (Int.odd_mul.mp hlcodd).1
  -- `d ≥ 2`, since `p₀`, `p₁` are even and `p_d` is odd
  have hd2 : 2 ≤ d := by
    by_contra hd
    rw [Polynomial.leadingCoeff, hpdeg] at hplc
    rcases (show d = 0 ∨ d = 1 by omega) with h | h
    · rw [h] at hplc; exact Int.not_even_iff_odd.mpr hplc hpc0
    · rw [h] at hplc; exact Int.not_even_iff_odd.mpr hplc hpc1
  exact ⟨hd2, by omega⟩

/-- For `k ≥ 1`, `Inv μ (c (u k))` with the pair `(1, W k + 1)`; `W k` has constant term `2`. -/
private theorem inv_c_iterate {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    (k : ℕ) : Inv μ (2 / ((fun s : ℝ => μ * s + 2)^[k + 1] 1 + 1)) := by
  have hW0 : (W (k + 1)).coeff 0 = 2 := by simp [W]
  have hodd : Odd ((W (k + 1) + 1).coeff 0) := by
    rw [coeff_add, hW0, coeff_one_zero]; decide
  have hne := aeval_ne_zero hH hodd
  rw [map_add, map_one, aeval_W] at hne
  refine ⟨1, W (k + 1) + 1, by simp, hodd, ?_⟩
  rw [map_add, map_one, aeval_W, mul_one]
  field_simp

/-! ### The invariant set -/

/-- `G`: the numbers `c^[j] 2` and `c^[j] (u k)`. -/
private def G (μ : ℝ) : Set ℝ :=
  {x | (∃ j : ℕ, x = (fun s : ℝ => 2 / (s + 1))^[j] 2) ∨
    ∃ j k : ℕ, x = (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => μ * s + 2)^[k] 1)}

/-- `U`: the numbers `u k`, and the numbers `s` with `Inv μ s` that lie in `G` when rational. -/
private def U (μ : ℝ) : Set ℝ :=
  {x | (∃ k : ℕ, x = (fun s : ℝ => μ * s + 2)^[k] 1) ∨ (Inv μ x ∧ ∀ r : ℚ, x = r → x ∈ G μ)}

private theorem G_c {μ x : ℝ} (hx : x ∈ G μ) : 2 / (x + 1) ∈ G μ := by
  rcases hx with ⟨j, rfl⟩ | ⟨j, k, rfl⟩
  · exact Or.inl ⟨j + 1, by rw [Function.iterate_succ_apply']⟩
  · exact Or.inr ⟨j + 1, k, by rw [Function.iterate_succ_apply']⟩

private theorem U_h {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) {x : ℝ}
    (hx : x ∈ U μ) : μ * x + 2 ∈ U μ := by
  rcases hx with ⟨k, rfl⟩ | ⟨hinv, -⟩
  · exact Or.inl ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
  · exact Or.inr ⟨inv_h hinv, fun r hr => absurd hr (inv_h_ne_rat hH hinv r)⟩

private theorem U_c {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) {x : ℝ}
    (hx : x ∈ U μ) : 2 / (x + 1) ∈ U μ := by
  rcases hx with ⟨k, rfl⟩ | ⟨hinv, hG⟩
  · rcases k with _ | k
    · exact Or.inl ⟨0, by norm_num⟩
    · exact Or.inr ⟨inv_c_iterate hH k, fun _ _ => Or.inr ⟨1, k + 1, rfl⟩⟩
  · obtain ⟨hx1, hcinv⟩ := inv_c hH hinv
    refine Or.inr ⟨hcinv, fun r hr => G_c (hG (2 / r - 1) ?_)⟩
    have hr0 : (r : ℝ) ≠ 0 := by
      rw [← hr]; exact div_ne_zero two_ne_zero hx1
    push_cast
    rw [← hr]; field_simp; ring

/-! ### The classification -/

/-- Under `H`, a rational start `q` reaching `1` or `2` under `mirrorStep lam` is on the trivial
list or equals `c^[j] (h^[k] 1)` for some `j, k`. -/
private theorem hits_forward {lam : ℝ} (H : ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1))
    {q : ℚ} (hn : ∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) :
    (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      ∃ j k : ℕ, (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) := by
  obtain ⟨n, hn⟩ := hn
  -- the start lies in `U`
  have hU : (q : ℝ) ∈ U lam⁻¹ := by
    by_contra hq
    let σ : ℚ⟮lam⟯ →+* ℝ := (ℚ⟮lam⟯).val.toRingHom
    have hσ : σ (AdjoinSimple.gen ℚ lam) = lam := AdjoinSimple.coe_gen ℚ lam
    have hq' : ((q : ℚ⟮lam⟯) : ℝ) = q := by
      change algebraMap ℚ⟮lam⟯ ℝ (q : ℚ⟮lam⟯) = q
      rw [map_ratCast]
    have hne := mirrorStep_iterate_ne_of_not_mem σ (U := U lam⁻¹) (Or.inl ⟨0, rfl⟩)
      (Or.inr ⟨inv_two _, fun _ _ => Or.inl ⟨0, rfl⟩⟩)
      (fun s hs => by rw [hσ]; exact U_h H hs) (fun s hs => U_c H hs)
      (t₀ := (q : ℚ⟮lam⟯)) (by rw [map_ratCast]; exact hq) n
    rw [hq'] at hne
    rcases hn with h | h
    · exact hne.1 h
    · exact hne.2 h
  rcases hU with ⟨k, hk⟩ | ⟨-, hG⟩
  · exact Or.inr ⟨0, k, hk⟩
  · rcases hG q rfl with ⟨j, hj⟩ | hjk
    · left
      refine (mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q).mp ⟨j, Or.inr ?_⟩
      rw [hj]
      exact iterate_c_iterate 0 j 2 zero_le_two
    · exact Or.inr hjk

/-- **Classification under the linear-coefficient parity condition.** Let `lam` be a real number
such that, if `lam > 0`, every `T ∈ ℤ[X]` with `T(lam⁻¹) = 0` has an even linear coefficient. A
rational start `q` reaches `1` or `2` under `mirrorStep lam` exactly when `q = 1`, or
`4 * (-2) ^ k * (q - 1) = q + 2` for some `k`, or `lam > 0` and `q = c^[j] (h^[k] 1)` for some
`j, k`, with `h s = lam⁻¹ * s + 2` and `c s = 2 / (s + 1)`. -/
theorem mirrorStep_hits_iff_of_linear_coeff_even {lam : ℝ}
    (H : 0 < lam → ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      0 < lam ∧ ∃ j k : ℕ, (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) := by
  rcases le_or_gt lam 0 with h0 | h0
  · rw [mirrorStep_hits_iff (Or.inl h0) q]
    simp only [show ¬ (0 < lam) from not_lt.mpr h0, false_and, or_false]
  · constructor
    · intro hn
      rcases hits_forward (H h0) hn with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h0, h⟩
    · rintro ((rfl | ⟨k, hk⟩) | ⟨-, j, k, hjk⟩)
      · exact ⟨0, Or.inl (by simp)⟩
      · exact ⟨k, Or.inr (iterate_eq_two lam k q (by exact_mod_cast hk))⟩
      · refine ⟨k + j, Or.inl ?_⟩
        rw [hjk]
        exact mirrorStep_iterate_central_iterate_corner h0 zero_le_one j k

/-! ### Rational values -/

/-- If `c^[j] x` is rational then `x` is rational: `c x = r` gives `x = -1` when `x + 1 = 0`, and
`x = 2 / r - 1` otherwise. -/
private theorem rat_of_iterate_c (j : ℕ) :
    ∀ x : ℝ, ∀ r : ℚ, (fun s : ℝ => 2 / (s + 1))^[j] x = r → ∃ r' : ℚ, x = r' := by
  induction j with
  | zero => intro x r hr; exact ⟨r, hr⟩
  | succ j ih =>
    intro x r hr
    rw [Function.iterate_succ_apply] at hr
    obtain ⟨r', hr'⟩ := ih _ r hr
    by_cases hx : x + 1 = 0
    · exact ⟨-1, by push_cast; linarith⟩
    · have hr0 : (r' : ℝ) ≠ 0 := by rw [← hr']; exact div_ne_zero two_ne_zero hx
      refine ⟨2 / r' - 1, ?_⟩
      push_cast
      rw [← hr']
      field_simp
      ring

/-- **Rational iterates and the shape of the minimal polynomial.** Let `lam` be real, `μ = lam⁻¹`,
`m = minpoly ℚ μ` of degree `d`, `h s = μ * s + 2`, `c s = 2 / (s + 1)` and `h_a s = a * s + 2`.
If `k = d` and `m.coeff i = 2` for `1 ≤ i < d`, or `k = d + 1` and `m.coeff i = h_a^[d - i] 1` for
`i ≤ d` with some `a ∈ ℚ`, then `h^[k] 1` is rational. If every `T ∈ ℤ[X]` with `T(μ) = 0` has an
even linear coefficient, `k ≥ 1` and `c^[j] (h^[k] 1)` is rational for some `j`, then `d ≥ 2` and
one of these two shapes holds. -/
theorem iterate_rational_iff_shape {lam : ℝ} {k : ℕ} :
    (((k = (minpoly ℚ lam⁻¹).natDegree ∧
          ∀ i, 1 ≤ i → i < k → (minpoly ℚ lam⁻¹).coeff i = 2) ∨
        (k = (minpoly ℚ lam⁻¹).natDegree + 1 ∧ ∃ a : ℚ, ∀ i < k,
          (minpoly ℚ lam⁻¹).coeff i = (fun s : ℚ => a * s + 2)^[k - 1 - i] 1)) →
      ∃ r : ℚ, (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 = (r : ℝ)) ∧
    ((∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) → 1 ≤ k →
      (∃ (j : ℕ) (q : ℚ), (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)) →
      2 ≤ (minpoly ℚ lam⁻¹).natDegree ∧
        ((k = (minpoly ℚ lam⁻¹).natDegree ∧
            ∀ i, 1 ≤ i → i < k → (minpoly ℚ lam⁻¹).coeff i = 2) ∨
          (k = (minpoly ℚ lam⁻¹).natDegree + 1 ∧ ∃ a : ℚ, ∀ i < k,
            (minpoly ℚ lam⁻¹).coeff i = (fun s : ℚ => a * s + 2)^[k - 1 - i] 1))) := by
  set m := minpoly ℚ lam⁻¹ with hm
  generalize hd : m.natDegree = d
  have hmμ : aeval lam⁻¹ m = 0 := minpoly.aeval ℚ lam⁻¹
  constructor
  · rintro (⟨hkd, hc⟩ | ⟨hkd, a, hc⟩)
    · rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · exact ⟨1, by subst hk0; simp⟩
      · -- `m = V d (2 - m.coeff 0)`
        have hint : IsIntegral ℚ lam⁻¹ := by
          by_contra hni
          have h0 : m = 0 := minpoly.eq_zero hni
          rw [h0, natDegree_zero] at hd
          omega
        have hmon : m.coeff k = 1 := by
          have := minpoly.monic hint
          rwa [Monic, leadingCoeff, ← hm, hd, ← hkd] at this
        have hV : V k (2 - m.coeff 0) = m := by
          ext i
          rw [coeff_V]
          rcases Nat.lt_trichotomy i k with hi | rfl | hi
          · rcases Nat.eq_zero_or_pos i with rfl | hi0
            · simp [show (0 : ℕ) ≠ k by omega, hk0]
            · simp [show i ≠ k by omega, hi, show i ≠ 0 by omega, hc i hi0 hi]
          · simp [show i ≠ 0 by omega, hmon]
          · rw [coeff_eq_zero_of_natDegree_lt (p := m) (n := i) (by omega)]
            simp [show i ≠ k by omega, show ¬ i < k by omega, show i ≠ 0 by omega]
        refine ⟨2 - m.coeff 0, ?_⟩
        have h := congrArg (aeval lam⁻¹) hV
        rw [aeval_V, hmμ, aeval_W] at h
        linear_combination h
    · -- `V (d + 1) (h_a^[d + 1] 1) = m * (X - C a)`
      set ha := fun s : ℚ => a * s + 2 with hha
      have hc' : ∀ i < d + 1, m.coeff i = ha^[d - i] 1 := by
        intro i hi
        rw [hc i (by omega), show k - 1 - i = d - i by omega]
      have hstep : ∀ n : ℕ, ha^[n + 1] 1 - ha^[n] 1 * a = 2 := fun n => by
        rw [Function.iterate_succ_apply']
        show a * ha^[n] 1 + 2 - ha^[n] 1 * a = 2
        ring
      have hV : V (d + 1) (ha^[d + 1] 1) = m * (X - C a) := by
        ext n
        rw [coeff_V]
        rcases n with _ | i
        · rw [mul_coeff_zero, hc' 0 (by omega), Function.iterate_succ_apply']
          simp [hha]
          ring
        · rw [coeff_mul_X_sub_C]
          rcases Nat.lt_trichotomy i d with hi | hi | hi
          · rw [hc' i (by omega), hc' (i + 1) (by omega),
              show d - i = (d - (i + 1)) + 1 by omega, hstep]
            simp [show i ≠ d by omega, show i < d by omega]
          · rw [hc' i (by omega), coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i + 1),
              show d - i = 0 by omega]
            simp [hi]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i),
              coeff_eq_zero_of_natDegree_lt (by omega : m.natDegree < i + 1)]
            simp [show i ≠ d by omega, show ¬ i < d by omega]
      refine ⟨ha^[d + 1] 1, ?_⟩
      have h := congrArg (aeval lam⁻¹) hV
      rw [aeval_V, map_mul, hmμ, zero_mul, aeval_W] at h
      rw [hkd]
      linear_combination h
  · rintro H hk ⟨j, q, hq⟩
    obtain ⟨r, hr⟩ := rat_of_iterate_c j _ q hq.symm
    have hW : aeval lam⁻¹ (W k) = (r : ℝ) := by rw [aeval_W]; exact hr
    obtain ⟨hint, hd2, hkd⟩ := degree_aux H hk hW
    rw [← hm, hd] at hd2 hkd
    refine ⟨hd2, ?_⟩
    obtain ⟨hVdeg, hVmon⟩ := monic_V hk r
    have hVμ : aeval lam⁻¹ (V k r) = 0 := by rw [aeval_V, hW, sub_self]
    have hdvd : m ∣ V k r := minpoly.dvd ℚ lam⁻¹ hVμ
    have hmmon : m.Monic := minpoly.monic hint
    rcases hkd with hkd | hkd
    · -- `V = m`
      have heq : V k r = m := eq_of_monic_of_dvd_of_natDegree_le hmmon hVmon hdvd (by omega)
      refine Or.inl ⟨hkd, fun i hi1 hik => ?_⟩
      rw [← heq, coeff_V]
      simp [show i ≠ k by omega, hik, show i ≠ 0 by omega]
    · -- `V = m * (X - C a)`
      obtain ⟨S, hS⟩ := hdvd
      have hSmon : S.Monic := hmmon.of_mul_monic_left (hS ▸ hVmon)
      have hSdeg : S.natDegree = 1 := by
        have := hmmon.natDegree_mul hSmon
        rw [← hS, hVdeg] at this
        omega
      have hSeq : S = X - C (-S.coeff 0) := by
        rw [C_neg, sub_neg_eq_add]; exact hSmon.eq_X_add_C hSdeg
      refine Or.inr ⟨hkd, -S.coeff 0, ?_⟩
      have h := coeff_of_eq_mul (m := m) (d := d) hd (r := r) (a := -S.coeff 0)
        (by rw [← hkd, hS, ← hSeq])
      rw [hkd]
      exact h

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
