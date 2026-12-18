/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorOddRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For every real multiplier lam and every real start t, if the orbit of t under the mirror-line reading reaches 1 or 2, then with mu = lam^(-1) the start is u_k = h^k(1) for some k, where h(s) = mu s + 2, or there are integer polynomials P, Q with odd constant terms such that t Q(mu) = 2 P(mu); the proof is an induction on the number of steps that pulls the multiplicative invariant back along the orbit with the polynomial pairs (X P + Q, Q) for the corner step, (Q, Q + 2 P) for the central step and (1, W_k + 1) for a central step onto some u_k with k >= 1, and excludes the degenerate cases lam = 0 and t = 0 because a successor at most 0 never reaches 1 or 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
and `t ≤ 2` to `2 / t - 1`. Write `μ = lam⁻¹` (so `μ = 0` when `lam = 0`), `h s = μ * s + 2` and
`u k = h^[k] 1`. `mirrorStep_hits_imp_iterate_or_odd_ratio` states, for every real `lam` and
every real `t`, that a start reaching `1` or `2` is some `u k` or satisfies `Inv μ t`: there are
`P Q : ℤ[X]` with odd constant terms and `t * Q(μ) = 2 * P(μ)`.

The invariant is multiplicative, so the backward steps need no division by `Q(μ)`:

* corner step, `t > 2`: `t = μ * t₁ + 2` with `t₁ = lam * (t - 2)`, so `u k` goes to `u (k + 1)`
  and `(P, Q)` goes to `(X * P + Q, Q)`;
* central step, `t ≤ 2`, `t ≠ 0`: `t * (t₁ + 1) = 2` with `t₁ = 2 / t - 1`, so `u 0 = 1` goes to
  `1`, `u (k + 1) = W (k + 1)(μ)` goes to the pair `(1, W (k + 1) + 1)`, whose second constant term
  is `3`, and `(P, Q)` goes to `(Q, Q + 2 * P)`.

The polynomials `W 0 = 1`, `W (k + 1) = X * W k + 2` evaluate to `u k` at `μ`. A successor
`t₁ ≤ 0` never reaches `1` or `2` (`iterate_nonpos` of `MirrorLineAddress`); this excludes
`lam = 0` in the corner step, where `t₁ = 0`, and `t = 0` in the central step, where `t₁ = -1`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! ### The invariant and the orbit of `1` -/

/-- `s * Q(μ) = 2 * P(μ)` for integer polynomials `P`, `Q` with odd constant terms. -/
private def Inv (μ s : ℝ) : Prop :=
  ∃ P Q : ℤ[X], Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧ s * aeval μ Q = 2 * aeval μ P

private theorem inv_two (μ : ℝ) : Inv μ 2 := ⟨1, 1, by simp, by simp, by simp⟩

/-- The corner step backwards: `(P, Q) ↦ (X * P + Q, Q)`. -/
private theorem inv_h {μ s : ℝ} (hs : Inv μ s) : Inv μ (μ * s + 2) := by
  obtain ⟨P, Q, hP, hQ, hsQ⟩ := hs
  refine ⟨X * P + Q, Q, by rwa [coeff_add, coeff_X_mul_zero, zero_add], hQ, ?_⟩
  simp only [map_add, map_mul, aeval_X]
  linear_combination μ * hsQ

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

/-- The constant term of `W (k + 1) + 1` is `3`. -/
private theorem odd_coeff_W_succ_add_one (k : ℕ) : Odd ((W (k + 1) + 1).coeff 0) := by
  have hW0 : (W (k + 1)).coeff 0 = 2 := by simp [W]
  rw [coeff_add, hW0, coeff_one_zero]; decide

/-! ### The conclusion pulled back along one step -/

/-- The conclusion: `t` is some `u k`, or `Inv μ t`. -/
private def S (μ t : ℝ) : Prop := (∃ k : ℕ, t = (fun s : ℝ => μ * s + 2)^[k] 1) ∨ Inv μ t

private theorem S_h {μ s : ℝ} (hs : S μ s) : S μ (μ * s + 2) := by
  rcases hs with ⟨k, rfl⟩ | hinv
  · exact Or.inl ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
  · exact Or.inr (inv_h hinv)

/-- The central step backwards from `2 / t - 1` to `t ≠ 0`. -/
private theorem S_c_back {μ t : ℝ} (ht : t ≠ 0) (hs : S μ (2 / t - 1)) : S μ t := by
  have key : t * ((2 / t - 1) + 1) = 2 := by
    rw [sub_add_cancel, mul_div_cancel₀ _ ht]
  rcases hs with ⟨k, hk⟩ | ⟨P, Q, hP, hQ, hPQ⟩
  · rcases k with _ | k
    · left
      refine ⟨0, ?_⟩
      simp only [Function.iterate_zero, id_eq] at hk ⊢
      rw [hk] at key; linarith
    · right
      refine ⟨1, W (k + 1) + 1, by simp, odd_coeff_W_succ_add_one k, ?_⟩
      rw [map_add, map_one, aeval_W, ← hk, mul_one]; exact key
  · right
    refine ⟨Q, Q + C 2 * P, hQ, ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul]; exact hQ.add_even (even_two_mul _)
    · simp only [map_add, map_mul, map_ofNat]
      linear_combination (aeval μ Q) * key - t * hPQ

/-- One backward step onto a positive successor. -/
private theorem S_of_step {lam t : ℝ} (hpos : 0 < mirrorStep lam t)
    (h : S lam⁻¹ (mirrorStep lam t)) : S lam⁻¹ t := by
  by_cases h2 : 2 < t
  · have hstep : mirrorStep lam t = lam * (t - 2) := by simp [mirrorStep, h2]
    rw [hstep] at h hpos
    have hl : lam ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have ht : lam⁻¹ * (lam * (t - 2)) + 2 = t := by
      rw [inv_mul_cancel_left₀ hl, sub_add_cancel]
    have := S_h h
    rwa [ht] at this
  · have hstep : mirrorStep lam t = 2 / t - 1 := by simp [mirrorStep, h2]
    rw [hstep] at h hpos
    have ht : t ≠ 0 := by
      rintro rfl
      rw [div_zero, zero_sub] at hpos
      linarith
    exact S_c_back ht h

/-! ### The necessary condition -/

/-- For every real `lam` and every real start `t` whose orbit under `mirrorStep lam` reaches `1`
or `2`, either `t = h^[k] 1` for `h s = lam⁻¹ * s + 2` and some `k`, or there are integer
polynomials `P`, `Q` with odd constant terms and `t * Q(lam⁻¹) = 2 * P(lam⁻¹)`. -/
theorem mirrorStep_hits_imp_iterate_or_odd_ratio (lam t : ℝ)
    (h : ∃ n : ℕ, (mirrorStep lam)^[n] t = 1 ∨ (mirrorStep lam)^[n] t = 2) :
    (∃ k : ℕ, t = (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) ∨
      ∃ P Q : ℤ[X], Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧
        t * aeval lam⁻¹ Q = 2 * aeval lam⁻¹ P := by
  obtain ⟨n, hn⟩ := h
  change S lam⁻¹ t
  induction n generalizing t with
  | zero =>
    rcases hn with h1 | h2
    · exact Or.inl ⟨0, h1⟩
    · change t = 2 at h2
      subst h2
      exact Or.inr (inv_two _)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hpos : 0 < mirrorStep lam t := by
      by_contra hle
      have := iterate_nonpos lam (not_lt.mp hle) n
      rcases hn with h1 | h2 <;> linarith
    exact S_of_step hpos (ih _ hn)

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
