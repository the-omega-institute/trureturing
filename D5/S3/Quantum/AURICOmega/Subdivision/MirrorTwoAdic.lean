/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorTwoAdic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a positive real lam such that every integer polynomial vanishing at 1 / lam has an even linear coefficient, a rational start q reaches 1 or 2 on the mirror line exactly when q is on the trivial list or q = c^j(h^k(1)) for some j, k, with h(s) = s / lam + 2 and c(s) = 2 / (s + 1); the proof uses the invariant s Q(1 / lam) = 2 P(1 / lam) with integer polynomials P, Q of odd constant term, which is preserved by h and c and forces h(s) to be irrational. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. Write
`μ = lam⁻¹`, `h s = μ * s + 2`, `c s = 2 / (s + 1)` and `u k = h^[k] 1`.

`mirrorStep_hits_iff_of_linear_coeff_even` classifies the rational starts reaching `1` or `2` for
`lam > 0` under the hypothesis `H`: every `T ∈ ℤ[X]` with `T(μ) = 0` has an even linear
coefficient. Applied to `X * T`, `H` gives that such `T` also have an even constant term (`F0`),
so `Q(μ) ≠ 0` whenever `Q(0)` is odd. The invariant `Inv μ s` says that `s * Q(μ) = 2 * P(μ)` for
some `P, Q ∈ ℤ[X]` with odd constant terms. It holds at `2`, it is preserved by `c` (pair
`(Q, Q + 2 P)`) and by `h` (pair `(X P + Q, Q)`), and `Inv μ s` forces `h s ∉ ℚ`: from
`h s = r` with `r - 2 = m / n` reduced, `2 n X P - m Q` vanishes at `μ`, `F0` gives `m = 2 m'`,
then `n X P - m' Q` vanishes at `μ`, `F0` gives `m'` even and `H` gives `n` even.
For `k ≥ 1`, `u k = W(μ)` with `W(0) = 2`, so `Inv μ (c (u k))` with the pair `(1, W + 1)`.

The set `U` of the numbers `u k` and of the numbers `s` with `Inv μ s` that are in
`G = {c^[j] 2} ∪ {c^[j] (u k)}` whenever rational contains `1` and `2` and is mapped into itself
by `h` and `c`, so the frozen `mirrorStep_iterate_ne_of_not_mem` puts every rational start
reaching `1` or `2` in `U`. A start `c^[j] 2` reaches `2` under `mirrorStep 0`, and the frozen
`mirrorStep_hits_iff` at the multiplier `0` puts it on the trivial list. Conversely
`mirrorStep lam (c y) = y` for `y > 0` and `mirrorStep lam (u (k + 1)) = u k` for `lam > 0`.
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

/-- For `k ≥ 1`, `u k = W(μ)` with `W(0) = 2`. -/
private theorem exists_poly_iterate (μ : ℝ) (k : ℕ) :
    ∃ W : ℤ[X], aeval μ W = (fun s : ℝ => μ * s + 2)^[k + 1] 1 ∧ W.coeff 0 = 2 := by
  induction k with
  | zero =>
    refine ⟨X + C 2, ?_, by simp⟩
    simp only [map_add, aeval_X, map_ofNat, zero_add, Function.iterate_one, mul_one]
  | succ k ih =>
    obtain ⟨W, hW, hW0⟩ := ih
    refine ⟨X * W + C 2, ?_, by simp⟩
    rw [Function.iterate_succ_apply', ← hW]
    simp only [map_add, map_mul, aeval_X, map_ofNat]

/-- For `k ≥ 1`, `Inv μ (c (u k))` with the pair `(1, W + 1)`. -/
private theorem inv_c_iterate {μ : ℝ} (hH : ∀ T : ℤ[X], aeval μ T = 0 → Even (T.coeff 1))
    (k : ℕ) : Inv μ (2 / ((fun s : ℝ => μ * s + 2)^[k + 1] 1 + 1)) := by
  obtain ⟨W, hW, hW0⟩ := exists_poly_iterate μ k
  have hodd : Odd ((W + 1).coeff 0) := by
    rw [coeff_add, hW0, coeff_one_zero]; decide
  have hne := aeval_ne_zero hH hodd
  rw [map_add, map_one, hW] at hne
  refine ⟨1, W + 1, by simp, hodd, ?_⟩
  rw [map_add, map_one, hW, mul_one]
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

/-- **Classification under the linear-coefficient parity condition.** Let `lam > 0` be such that
every `T ∈ ℤ[X]` with `T(lam⁻¹) = 0` has an even linear coefficient. A rational start `q` reaches
`1` or `2` under `mirrorStep lam` exactly when `q = 1`, or `4 * (-2) ^ k * (q - 1) = q + 2` for
some `k`, or `q = c^[j] (h^[k] 1)` for some `j, k`, with `h s = lam⁻¹ * s + 2` and
`c s = 2 / (s + 1)`. -/
theorem mirrorStep_hits_iff_of_linear_coeff_even {lam : ℝ} (hpos : 0 < lam)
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

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
