/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every real multiplier lam, every real start t and every n, if the n-th point of the orbit of t under the mirror-line reading is 1 or 2, then with mu = lam^(-1) and h(s) = mu s + 2 the start is h^k(1) for some k <= n with lam > 0 when k >= 1, or there are m <= n and integer polynomials P, Q of degree at most n, constant when lam <= 0, with nonnegative coefficients and odd constant terms satisfying 2 (-2)^m (2 P(0) - Q(0)) = P(0) + Q(0), such that Q(mu) > 0 and t Q(mu) = 2 P(mu); the proof is an induction on n that pulls the witness back along the orbit with (X P + Q, Q, 0) for the corner step, (Q, Q + 2 P, m + 1) for the central step and (1, W_k + 1, 1) for a central step onto h^k(1) with k >= 1, where W_0 = 1 and W_(k+1) = X W_k + 2, and excludes successors at most 0, which never reach 1 or 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
and `t ≤ 2` to `2 / t - 1`. Write `μ = lam⁻¹` (so `μ = 0` when `lam = 0`), `h s = μ * s + 2` and
`u k = h^[k] 1`. `mirrorStep_hits_imp_iterate_or_odd_ratio` states, for every real `lam`, every
real `t` and every `n`, that a start whose `n`-th orbit point is `1` or `2` is some `u k` with
`k ≤ n` and `0 < lam` when `k ≠ 0`, or satisfies `Inv lam n t`: there are `m ≤ n` and
`P Q : ℤ[X]` of degree at most `n`, constant unless `0 < lam`, with nonnegative coefficients,
odd constant terms `p`, `q` and `2 * (-2) ^ m * (2 * p - q) = p + q`, such that `0 < Q(μ)` and
`t * Q(μ) = 2 * P(μ)`. The relation on `p`, `q` is the homogeneous form of the trivial-list
equation `4 * (-2) ^ m * (x - 1) = x + 2` of `MirrorLineAddress` at `x = 2 * p / q`.

The invariant is multiplicative, so the backward steps need no division by `Q(μ)`:

* corner step, `t > 2`: `t = μ * t₁ + 2` with `t₁ = lam * (t - 2) > 0`, so `0 < lam`, `u k` goes
  to `u (k + 1)` and `(P, Q, m)` goes to `(X * P + Q, Q, 0)`;
* central step, `t ≤ 2`: `t * (t₁ + 1) = 2` with `t₁ = 2 / t - 1 > 0`, so `u 0 = 1` goes to `1`,
  `u (k + 1) = W (k + 1)(μ)` goes to `(1, W (k + 1) + 1, 1)`, whose constant terms are `1` and
  `3`, and `(P, Q, m)` goes to `(Q, Q + 2 * P, m + 1)` with `(Q + 2 * P)(μ) = (1 + t₁) * Q(μ)`.

The polynomials `W 0 = 1`, `W (k + 1) = X * W k + 2` evaluate to `u k` at `μ`. A successor
`t₁ ≤ 0` never reaches `1` or `2` (`iterate_nonpos` of `MirrorLineAddress`); this excludes
`lam ≤ 0` in the corner step and `t ≤ 0` in the central step.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! ### Coefficients and degrees -/

private theorem coeff_one_nonneg (i : ℕ) : 0 ≤ (1 : ℤ[X]).coeff i := by
  rw [coeff_one]; split_ifs <;> omega

private theorem coeff_X_mul_nonneg {P : ℤ[X]} (hP : ∀ i, 0 ≤ P.coeff i) (i : ℕ) :
    0 ≤ (X * P).coeff i := by
  rcases i with _ | i
  · rw [coeff_X_mul_zero]
  · rw [coeff_X_mul]; exact hP i

private theorem natDegree_X_mul_le (P : ℤ[X]) : (X * P).natDegree ≤ P.natDegree + 1 := by
  have h1 := natDegree_mul_le (p := (X : ℤ[X])) (q := P)
  have h2 := natDegree_X_le (R := ℤ)
  omega

private theorem natDegree_add_C_two_mul_le (P Q : ℤ[X]) :
    (Q + C 2 * P).natDegree ≤ max Q.natDegree P.natDegree := by
  refine (natDegree_add_le _ _).trans (max_le_max le_rfl ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]

/-! ### The invariant and the orbit of `1` -/

/-- After `n` steps: `m ≤ n` and `P`, `Q` of degree at most `n`, constant unless `0 < lam`, with
nonnegative coefficients, odd constant terms `p`, `q`, `2 * (-2) ^ m * (2 * p - q) = p + q`,
`0 < Q(lam⁻¹)` and `s * Q(lam⁻¹) = 2 * P(lam⁻¹)`. -/
private def Inv (lam : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∃ (P Q : ℤ[X]) (m : ℕ), m ≤ n ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
    (0 < lam ∨ (P.natDegree = 0 ∧ Q.natDegree = 0)) ∧
    (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
    Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧
    2 * (-2) ^ m * (2 * P.coeff 0 - Q.coeff 0) = P.coeff 0 + Q.coeff 0 ∧
    0 < aeval lam⁻¹ Q ∧ s * aeval lam⁻¹ Q = 2 * aeval lam⁻¹ P

/-- The start `2`: `(P, Q, m) = (1, 1, 0)`. -/
private theorem inv_two (lam : ℝ) : Inv lam 0 2 :=
  ⟨1, 1, 0, le_rfl, by simp, by simp, Or.inr ⟨natDegree_one, natDegree_one⟩, coeff_one_nonneg,
    coeff_one_nonneg, by simp, by simp, by simp, by simp, by simp⟩

/-- The corner step backwards: `(P, Q, m) ↦ (X * P + Q, Q, 0)`. -/
private theorem inv_h {lam s : ℝ} {n : ℕ} (hl : 0 < lam) (hs : Inv lam n s) :
    Inv lam (n + 1) (lam⁻¹ * s + 2) := by
  obtain ⟨P, Q, m, -, hPn, hQn, -, hP, hQ, -, hQ0, -, hQpos, hsQ⟩ := hs
  have hc : (X * P + Q).coeff 0 = Q.coeff 0 := by rw [coeff_add, coeff_X_mul_zero, zero_add]
  refine ⟨X * P + Q, Q, 0, Nat.zero_le _, ?_, by omega, Or.inl hl, ?_, hQ, ?_, hQ0, ?_, hQpos,
    ?_⟩
  · have := natDegree_X_mul_le P
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · intro i
    rw [coeff_add]
    have h1 := coeff_X_mul_nonneg hP i
    have h2 := hQ i
    linarith
  · rwa [hc]
  · rw [hc]; ring
  · simp only [map_add, map_mul, aeval_X]
    linear_combination lam⁻¹ * hsQ

/-- `W 0 = 1` and `W (k + 1) = X * W k + 2`. -/
private noncomputable def W : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => X * W k + C 2

private theorem aeval_W (μ : ℝ) (k : ℕ) :
    aeval μ (W k) = (fun s : ℝ => μ * s + 2)^[k] 1 := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [W, map_add, map_mul, aeval_X, map_ofNat]

private theorem coeff_W_succ_zero (k : ℕ) : (W (k + 1)).coeff 0 = 2 := by simp [W]

private theorem coeff_W_nonneg (k i : ℕ) : 0 ≤ (W k).coeff i := by
  induction k generalizing i with
  | zero => exact coeff_one_nonneg i
  | succ k ih =>
    simp only [W, coeff_add, coeff_C]
    have := coeff_X_mul_nonneg ih i
    split_ifs <;> linarith

private theorem natDegree_W_le (k : ℕ) : (W k).natDegree ≤ k := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    have := natDegree_X_mul_le (W k)
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by simp))

/-! ### The conclusion pulled back along one step -/

/-- The conclusion after `n` steps: `t` is some `u k` with `k ≤ n` and `0 < lam` when `k ≠ 0`,
or `Inv lam n t`. -/
private def S (lam : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  (∃ k ≤ n, (k = 0 ∨ 0 < lam) ∧ t = (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) ∨ Inv lam n t

private theorem S_h {lam s : ℝ} {n : ℕ} (hl : 0 < lam) (hs : S lam n s) :
    S lam (n + 1) (lam⁻¹ * s + 2) := by
  rcases hs with ⟨k, hk, -, rfl⟩ | hinv
  · exact Or.inl ⟨k + 1, by omega, Or.inr hl, by rw [Function.iterate_succ_apply']⟩
  · exact Or.inr (inv_h hl hinv)

/-- The central step backwards from `2 / t - 1 > 0` to `t ≠ 0`. -/
private theorem S_c_back {lam t : ℝ} {n : ℕ} (ht : t ≠ 0) (h1 : 0 < 2 / t - 1)
    (hs : S lam n (2 / t - 1)) : S lam (n + 1) t := by
  have key : t * ((2 / t - 1) + 1) = 2 := by
    rw [sub_add_cancel, mul_div_cancel₀ _ ht]
  rcases hs with ⟨k, hkn, hkl, hk⟩ |
      ⟨P, Q, m, hm, hPn, hQn, hdeg, hP, hQ, -, hQ0, hJ, hQpos, hPQ⟩
  · rcases k with _ | k
    · left
      refine ⟨0, Nat.zero_le _, Or.inl rfl, ?_⟩
      simp only [Function.iterate_zero, id_eq] at hk ⊢
      rw [hk] at key; linarith
    · have hl : 0 < lam := hkl.resolve_left (Nat.succ_ne_zero k)
      have hW : (W (k + 1) + 1).coeff 0 = 3 := by
        rw [coeff_add, coeff_W_succ_zero, coeff_one_zero]; norm_num
      have hev : aeval lam⁻¹ (W (k + 1) + 1) = 2 / t - 1 + 1 := by
        rw [map_add, map_one, aeval_W, ← hk]
      right
      refine ⟨1, W (k + 1) + 1, 1, by omega, by simp, ?_, Or.inl hl, coeff_one_nonneg, ?_,
        by simp, ?_, ?_, ?_, ?_⟩
      · have := natDegree_W_le (k + 1)
        exact (natDegree_add_le _ _).trans (max_le (by omega) (by simp))
      · intro i
        rw [coeff_add]
        have h2 := coeff_W_nonneg (k + 1) i
        have h3 := coeff_one_nonneg i
        linarith
      · rw [hW]; decide
      · rw [hW, coeff_one_zero]; norm_num
      · rw [hev]; linarith
      · rw [hev, map_one, mul_one]; exact key
  · have hval : aeval lam⁻¹ (Q + C 2 * P) = (1 + (2 / t - 1)) * aeval lam⁻¹ Q := by
      simp only [map_add, map_mul, map_ofNat]
      linear_combination (-1 : ℝ) * hPQ
    have hdQ := natDegree_add_C_two_mul_le P Q
    right
    refine ⟨Q, Q + C 2 * P, m + 1, by omega, by omega, ?_, ?_, hQ, ?_, hQ0, ?_, ?_, ?_, ?_⟩
    · exact hdQ.trans (max_le (by omega) (by omega))
    · rcases hdeg with hl | ⟨hP0, hQ0'⟩
      · exact Or.inl hl
      · exact Or.inr ⟨hQ0', by omega⟩
    · intro i
      rw [coeff_add, coeff_C_mul]
      have h2 := hP i
      have h3 := hQ i
      linarith
    · rw [coeff_add, coeff_C_mul]; exact hQ0.add_even (even_two_mul _)
    · rw [coeff_add, coeff_C_mul]
      linear_combination 2 * hJ
    · rw [hval]; exact mul_pos (by linarith) hQpos
    · rw [hval]
      linear_combination aeval lam⁻¹ Q * key

/-- One backward step onto a positive successor. -/
private theorem S_of_step {lam t : ℝ} {n : ℕ} (hpos : 0 < mirrorStep lam t)
    (h : S lam n (mirrorStep lam t)) : S lam (n + 1) t := by
  by_cases h2 : 2 < t
  · have hstep : mirrorStep lam t = lam * (t - 2) := by simp [mirrorStep, h2]
    rw [hstep] at h hpos
    have hl : 0 < lam := by
      by_contra hle
      have := not_lt.mp hle
      nlinarith
    have ht : lam⁻¹ * (lam * (t - 2)) + 2 = t := by
      rw [inv_mul_cancel_left₀ hl.ne', sub_add_cancel]
    have := S_h hl h
    rwa [ht] at this
  · have hstep : mirrorStep lam t = 2 / t - 1 := by simp [mirrorStep, h2]
    rw [hstep] at h hpos
    have ht : t ≠ 0 := by
      rintro rfl
      rw [div_zero, zero_sub] at hpos
      linarith
    exact S_c_back ht hpos h

/-! ### The necessary condition -/

/-- For every real `lam`, every real start `t` and every `n` with `(mirrorStep lam)^[n] t` equal
to `1` or `2`: either `t = h^[k] 1` for `h s = lam⁻¹ * s + 2` and some `k ≤ n`, with `0 < lam`
when `k ≠ 0`; or there are `m ≤ n` and integer polynomials `P`, `Q` of degree at most `n`,
constant unless `0 < lam`, with nonnegative coefficients and odd constant terms `p`, `q`
satisfying `2 * (-2) ^ m * (2 * p - q) = p + q`, such that `0 < Q(lam⁻¹)` and
`t * Q(lam⁻¹) = 2 * P(lam⁻¹)`. -/
theorem mirrorStep_hits_imp_iterate_or_odd_ratio (lam t : ℝ) (n : ℕ)
    (h : (mirrorStep lam)^[n] t = 1 ∨ (mirrorStep lam)^[n] t = 2) :
    (∃ k ≤ n, (k = 0 ∨ 0 < lam) ∧ t = (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) ∨
      ∃ (P Q : ℤ[X]) (m : ℕ), m ≤ n ∧ P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
        (0 < lam ∨ (P.natDegree = 0 ∧ Q.natDegree = 0)) ∧
        (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
        Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧
        2 * (-2) ^ m * (2 * P.coeff 0 - Q.coeff 0) = P.coeff 0 + Q.coeff 0 ∧
        0 < aeval lam⁻¹ Q ∧ t * aeval lam⁻¹ Q = 2 * aeval lam⁻¹ P := by
  change S lam n t
  induction n generalizing t with
  | zero =>
    rcases h with h1 | h2
    · exact Or.inl ⟨0, le_rfl, Or.inl rfl, h1⟩
    · change t = 2 at h2
      subst h2
      exact Or.inr (inv_two lam)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have hpos : 0 < mirrorStep lam t := by
      by_contra hle
      have := iterate_nonpos lam (not_lt.mp hle) n
      rcases h with h1 | h2 <;> linarith
    exact S_of_step hpos (ih _ h)

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
