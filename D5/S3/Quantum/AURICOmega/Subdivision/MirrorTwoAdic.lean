/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real lam such that every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q reaches 1 or 2 on the mirror line exactly when q is on the trivial list or lam > 0 and q = c^j(h^k(1)) for some j and k, with h(s) = s / lam + 2 and c(s) = 2 / (s + 1); and whenever c^j(h^k(1)) is rational with k >= 1, k is the degree d of lam over Q or d + 1, 1 / lam is a root of a primitive integer polynomial p of degree d that is X^d modulo 2, with p_1 = 2 mod 4 when k = d and p_0 = 2 mod 4 when k = d + 1, and h^k(1) has even numerator and odd denominator, the numerator 2 mod 4 when k = d + 1; the proof uses the invariant s Q(1 / lam) = 2 P(1 / lam) with integer polynomials P, Q of odd constant term, which is preserved by h and c and forces h(s) to be irrational, and, via Gauss's lemma, a comparison of b W_k - a = p S modulo 2 and 4, where h^k(1) = a / b and W_k = X^k + 2 X^(k-1) + ... + 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Ring.Int.Parity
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
`μ = lam⁻¹`, `h s = μ * s + 2`, `c s = 2 / (s + 1)`, `u k = h^[k] 1` and `d` for the degree of
`lam` over `ℚ`. The hypothesis `H` says that every `T ∈ ℤ[X]` with `T(μ) = 0` has an even linear
coefficient.

`mirrorStep_hits_iff_of_linear_coeff_even`: under `H`, a rational start reaches `1` or `2` exactly
when it is on the trivial list, or `lam > 0` and it equals `c^[j] (u k)` for some `j, k`.
`iterate_rational_of_linear_coeff_even`: under `H`, if `c^[j] (u k)` is rational and `k ≥ 1`, then
`k = d` or `k = d + 1`, `μ` is a root of a primitive `p ∈ ℤ[X]` of degree `d` with `p ≡ X ^ d`
modulo `2`, `p₁ ≡ 2 (mod 4)` if `k = d` and `p₀ ≡ 2 (mod 4)` if `k = d + 1`, and `u k` is a rational
number with even numerator and odd denominator, the numerator `≡ 2 (mod 4)` if `k = d + 1`.

Applied to `X * T`, `H` gives that such `T` also have an even constant term (`F0`), so `Q(μ) ≠ 0`
whenever `Q(0)` is odd. The invariant `Inv μ s` says that `s * Q(μ) = 2 * P(μ)` for some
`P, Q ∈ ℤ[X]` with odd constant terms. It holds at `2`, it is preserved by `c` (pair
`(Q, Q + 2 P)`) and by `h` (pair `(X P + Q, Q)`), and `Inv μ s` forces `h s ∉ ℚ`: from
`h s = r` with `r - 2 = m / n` reduced, `2 n X P - m Q` vanishes at `μ`, `F0` gives `m = 2 m'`,
then `n X P - m' Q` vanishes at `μ`, `F0` gives `m'` even and `H` gives `n` even.
With `W 0 = 1`, `W (k + 1) = X * W k + 2`, `u k = W k (μ)`, and for `k ≥ 1` the constant term of
`W k` is `2`, so `Inv μ (c (u k))` with the pair `(1, W k + 1)`.

The set `U` of the numbers `u k` and of the numbers `s` with `Inv μ s` that are in
`G = {c^[j] 2} ∪ {c^[j] (u k)}` whenever rational contains `1` and `2` and is mapped into itself
by `h` and `c`, so the frozen `mirrorStep_iterate_ne_of_not_mem` puts every rational start
reaching `1` or `2` in `U`. A start `c^[j] 2` reaches `2` under `mirrorStep 0`, and the frozen
`mirrorStep_hits_iff` at the multiplier `0` puts it on the trivial list. Conversely
`mirrorStep lam (c y) = y` for `y > 0` and `mirrorStep lam (u (k + 1)) = u k` for `lam > 0`
(`hits_iff_all_iterates`). For `lam ≤ 0` the frozen `mirrorStep_hits_iff` gives the trivial list.

Rational values: `c x = r` forces `x = -1` or `x = 2 / r - 1`, so `c^[j] (u k)` rational makes
`u k` rational. If `u k = a / b` in lowest terms, `b > 0` and `k ≥ 1`, then `T₀ = b W k - a` has
degree `k` and vanishes at `μ`. Let `p` be a primitive integer polynomial with root `μ` whose image
in `ℚ[X]` divides the minimal polynomial of `μ` and has its degree. By Gauss's lemma
(`IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`), `T₀ = p S` in `ℤ[X]`, and `S` has degree
`f = k - d`, since `μ` and `lam` generate the same subfield and so have the same degree. `H` on `p`
and on `X p` makes `p₀`, `p₁` even. The constant term `2 b - a = p₀ s₀` of `T₀` is then even, so
`a` is even and `b` is odd. Modulo `2`, `T₀ ≡ X^k`; additivity of the trailing degree in
`(ZMod 2)[X]` makes the coefficients of `S` of index below `f` and of `p` of index below `d` even,
and `b = p_d s_f` makes both leading coefficients odd, so `d ≥ 2`. The linear coefficient of `T₀`
gives `2 b = p₀ s₁ + p₁ s₀`. If `f ≥ 2` the right side is divisible by `4`, against `b` odd, so
`f ≤ 1`. If `f = 0` then `s₁ = 0` and `s₀` is odd, so `p₁ ≡ 2 (mod 4)`; if `f = 1` then `s₁` is
odd and `s₀` even, so `p₀ ≡ 2 (mod 4)`, and `a = 2 b - p₀ s₀ ≡ 2 (mod 4)`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic

open IntermediateField Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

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

/-- `x⁻¹` and `x` have the same degree over `ℚ`: they generate the same subfield. -/
private theorem natDegree_minpoly_inv {x : ℝ} (hx : IsIntegral ℚ x) :
    (minpoly ℚ x⁻¹).natDegree = (minpoly ℚ x).natDegree := by
  rw [← IntermediateField.adjoin.finrank hx, ← IntermediateField.adjoin.finrank hx.inv]
  have : IntermediateField.adjoin ℚ {x⁻¹} = IntermediateField.adjoin ℚ {x} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ x)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ x⁻¹)
  rw [this]

/-- Under `H` at `μ`, if `W k (μ) = r` is rational with `k ≥ 1`, then `μ` is algebraic, `k` is the
degree `d` of `μ` or `d + 1`, `μ` is a root of a primitive integer polynomial `p` of degree `d` that
is `X ^ d` modulo `2`, with `p₁ ≡ 2 (mod 4)` when `k = d` and `p₀ ≡ 2 (mod 4)` when `k = d + 1`, and
`r` has an even numerator, `≡ 2 (mod 4)` when `k = d + 1`, and an odd denominator. -/
private theorem degree_aux {μ : ℝ} (H : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1)) {k : ℕ}
    (hk : 1 ≤ k) {r : ℚ} (hr : aeval μ (W k) = (r : ℝ)) :
    IsIntegral ℚ μ ∧
      (∃ p : ℤ[X], p.IsPrimitive ∧ aeval μ p = 0 ∧ p.natDegree = (minpoly ℚ μ).natDegree ∧
        Odd p.leadingCoeff ∧ (∀ i < p.natDegree, Even (p.coeff i)) ∧
        (k = (minpoly ℚ μ).natDegree → p.coeff 1 % 4 = 2) ∧
        (k = (minpoly ℚ μ).natDegree + 1 → p.coeff 0 % 4 = 2)) ∧
      Even r.num ∧ Odd (r.den : ℤ) ∧ (k = (minpoly ℚ μ).natDegree + 1 → r.num % 4 = 2) ∧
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
  have hSlc : Odd S.leadingCoeff := (Int.odd_mul.mp hlcodd).2
  -- `p ≡ X ^ d (mod 2)`
  have hlow : ∀ i < p.natDegree, Even (p.coeff i) := by
    intro i hi
    have hSt := natTrailingDegree_le_natDegree (S.map φ)
    have hSd : (S.map φ).natDegree ≤ S.natDegree := natDegree_map_le
    have h0 := coeff_eq_zero_of_lt_natTrailingDegree (p := p.map φ) (n := i) (by omega)
    rw [coeff_map] at h0
    exact (ZMod.intCast_eq_zero_iff_even).mp (by simpa [φ] using h0)
  -- `d ≥ 2`, since `p₀`, `p₁` are even and `p_d` is odd
  have hd2 : 2 ≤ d := by
    by_contra hd
    rw [Polynomial.leadingCoeff, hpdeg] at hplc
    rcases (show d = 0 ∨ d = 1 by omega) with h | h
    · rw [h] at hplc; exact Int.not_even_iff_odd.mpr hplc hpc0
    · rw [h] at hplc; exact Int.not_even_iff_odd.mpr hplc hpc1
  -- the linear coefficient `2 b = p₀ s₁ + p₁ s₀` of `T₀`
  have hTc1 : b * 2 = p.coeff 0 * S.coeff 1 + p.coeff 1 * S.coeff 0 := by
    have h : T.coeff 1 = b * 2 := by
      rw [hTdef, coeff_T0]
      simp [show (1 : ℕ) ≠ k by omega, show 1 < k by omega]
    rw [hS, mul_coeff_one] at h
    exact h.symm
  have hp1 : k = d → p.coeff 1 % 4 = 2 := by
    intro hkd
    have hS0 : S.natDegree = 0 := by omega
    have hs1 : S.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hs0 : Odd (S.coeff 0) := by
      rwa [Polynomial.leadingCoeff, hS0] at hSlc
    obtain ⟨x1, hx1⟩ := hpc1
    rw [hs1, hx1, mul_zero, zero_add] at hTc1
    have hb' : b = x1 * S.coeff 0 := by linarith
    have hodd : Odd (x1 * S.coeff 0) := by rw [← hb']; exact hbodd
    have hx1o : Odd x1 := (Int.odd_mul.mp hodd).1
    obtain ⟨m, hm⟩ := hx1o
    rw [hx1, hm]; omega
  have hp0 : k = d + 1 → p.coeff 0 % 4 = 2 := by
    intro hkd
    have hS1 : S.natDegree = 1 := by omega
    have hs1 : Odd (S.coeff 1) := by
      rwa [Polynomial.leadingCoeff, hS1] at hSlc
    obtain ⟨y0, hy0⟩ := hSeven 0 (by omega)
    obtain ⟨x0, hx0⟩ := hpc0
    obtain ⟨x1, hx1⟩ := hpc1
    rw [hx0, hx1, hy0] at hTc1
    have hb' : x0 * S.coeff 1 = b - 2 * (x1 * y0) := by linarith
    have hodd : Odd (x0 * S.coeff 1) := by
      rw [hb']; exact hbodd.sub_even (even_two_mul _)
    obtain ⟨m, hm⟩ := (Int.odd_mul.mp hodd).1
    rw [hx0, hm]; omega
  -- the numerator of `r` modulo `4` when `k = d + 1`
  have hmod4 : k = d + 1 → r.num % 4 = 2 := by
    intro hkd
    obtain ⟨y0, hy0⟩ := hSeven 0 (by omega)
    obtain ⟨x0, hx0⟩ := hpc0
    obtain ⟨m, hm⟩ := hbodd
    have h := hTc0
    rw [hS, mul_coeff_zero, hx0, hy0] at h
    have : a = b * 2 - (x0 + x0) * (y0 + y0) := by linarith
    rw [ha_def] at this
    rw [this, hm]; ring_nf; omega
  exact ⟨⟨p, hpprim, hpμ, hpdeg, hplc, hlow, hp1, hp0⟩, haeven, hbodd, hmod4, by omega⟩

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

/-! ### Orbits -/

/-- **Forward lemma.** For every multiplier `lam'` and `x > 0`,
`(mirrorStep lam')^[j] (c^[j] x) = x`. -/
private theorem iterate_c_iterate (lam' : ℝ) (j : ℕ) :
    ∀ x : ℝ, 0 < x → (mirrorStep lam')^[j] ((fun s : ℝ => 2 / (s + 1))^[j] x) = x := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    have hc : 0 < 2 / (x + 1) := by positivity
    rw [Function.iterate_succ_apply' (mirrorStep lam'), Function.iterate_succ_apply, ih _ hc]
    have hle : ¬ 2 < 2 / (x + 1) := by
      rw [not_lt, div_le_iff₀ (by linarith)]; linarith
    simp only [mirrorStep, hle, ↓reduceIte]
    field_simp
    ring

/-- For `lam > 0`, `u k > 0` and `(mirrorStep lam)^[k] (u k) = 1`. -/
private theorem iterate_h_iterate {lam : ℝ} (hpos : 0 < lam) (k : ℕ) :
    0 < (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 ∧
      (mirrorStep lam)^[k] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) = 1 := by
  induction k with
  | zero => exact ⟨one_pos, rfl⟩
  | succ k ih =>
    obtain ⟨hu, hit⟩ := ih
    have hμ : 0 < lam⁻¹ := inv_pos.mpr hpos
    rw [Function.iterate_succ_apply' (fun s : ℝ => lam⁻¹ * s + 2),
      Function.iterate_succ_apply (mirrorStep lam)]
    refine ⟨by positivity, ?_⟩
    have hgt : 2 < lam⁻¹ * (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 + 2 := by
      have := mul_pos hμ hu; linarith
    simp only [mirrorStep, hgt, ↓reduceIte]
    rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, hit]

/-! ### The classification -/

/-- For `lam > 0` and `H`, a rational start `q` reaches `1` or `2` under `mirrorStep lam` exactly
when `q = 1`, or `4 * (-2) ^ k * (q - 1) = q + 2` for some `k`, or `q = c^[j] (h^[k] 1)` for some
`j, k`, with `h s = lam⁻¹ * s + 2` and `c s = 2 / (s + 1)`. -/
private theorem hits_iff_all_iterates {lam : ℝ} (hpos : 0 < lam)
    (H : ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      ∃ j k : ℕ, (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) := by
  constructor
  · rintro ⟨n, hn⟩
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
        exact iterate_c_iterate 0 j 2 two_pos
      · exact Or.inr hjk
  · rintro ((rfl | ⟨k, hk⟩) | ⟨j, k, hjk⟩)
    · exact ⟨0, Or.inl (by simp)⟩
    · exact ⟨k, Or.inr (iterate_eq_two lam k q (by exact_mod_cast hk))⟩
    · obtain ⟨hu, hit⟩ := iterate_h_iterate hpos k
      refine ⟨k + j, Or.inl ?_⟩
      rw [Function.iterate_add_apply, hjk, iterate_c_iterate lam j _ hu, hit]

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

/-- **Classification under the linear-coefficient parity condition.** Let `lam` be a real number
such that every `T ∈ ℤ[X]` with `T(lam⁻¹) = 0` has an even linear coefficient. A rational start `q`
reaches `1` or `2` under `mirrorStep lam` exactly when `q = 1`, or `4 * (-2) ^ k * (q - 1) = q + 2`
for some `k`, or `lam > 0` and `q = c^[j] (h^[k] 1)` for some `j, k`, with `h s = lam⁻¹ * s + 2` and
`c s = 2 / (s + 1)`. -/
theorem mirrorStep_hits_iff_of_linear_coeff_even {lam : ℝ}
    (H : ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      0 < lam ∧ ∃ j k : ℕ, (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) := by
  rcases le_or_gt lam 0 with h0 | h0
  · rw [mirrorStep_hits_iff (Or.inl h0) q]
    simp only [show ¬ (0 < lam) from not_lt.mpr h0, false_and, or_false]
  · rw [hits_iff_all_iterates h0 H q]
    simp only [h0, true_and]

/-- **Rational values of the iterates.** Let `lam` be a real number such that every `T ∈ ℤ[X]` with
`T(lam⁻¹) = 0` has an even linear coefficient, and let `d` be the degree of `lam` over `ℚ`. If
`c^[j] (h^[k] 1)` is a rational number `q` with `k ≥ 1`, where `h s = lam⁻¹ * s + 2` and
`c s = 2 / (s + 1)`, then `k = d` or `k = d + 1`; `lam⁻¹` is a root of a primitive integer
polynomial `p` of degree `d` with odd leading coefficient and even lower coefficients, with
`p₁ ≡ 2 (mod 4)` when `k = d` and `p₀ ≡ 2 (mod 4)` when `k = d + 1`; and `h^[k] 1` is a rational
number with even numerator and odd denominator, the numerator `≡ 2 (mod 4)` when `k = d + 1`. -/
theorem iterate_rational_of_linear_coeff_even {lam : ℝ}
    (H : ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) {j k : ℕ} (hk : 1 ≤ k) {q : ℚ}
    (hq : (q : ℝ) =
      (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)) :
    (k = (minpoly ℚ lam).natDegree ∨ k = (minpoly ℚ lam).natDegree + 1) ∧
      (∃ p : ℤ[X], p.IsPrimitive ∧ aeval lam⁻¹ p = 0 ∧
        p.natDegree = (minpoly ℚ lam).natDegree ∧ Odd p.leadingCoeff ∧
        (∀ i < p.natDegree, Even (p.coeff i)) ∧
        (k = (minpoly ℚ lam).natDegree → p.coeff 1 % 4 = 2) ∧
        (k = (minpoly ℚ lam).natDegree + 1 → p.coeff 0 % 4 = 2)) ∧
      ∃ r : ℚ, (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 = (r : ℝ) ∧ Even r.num ∧ Odd (r.den : ℤ) ∧
        (k = (minpoly ℚ lam).natDegree + 1 → r.num % 4 = 2) := by
  obtain ⟨r, hr⟩ := rat_of_iterate_c j _ q hq.symm
  have hW : aeval lam⁻¹ (W k) = (r : ℝ) := by rw [aeval_W]; exact hr
  obtain ⟨hint, hp, hnum, hden, hmod, hkd⟩ := degree_aux H hk hW
  have e := natDegree_minpoly_inv hint
  rw [inv_inv] at e
  rw [e]
  exact ⟨hkd, hp, r, hr, hnum, hden, hmod⟩

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
