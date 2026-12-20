/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorLargeFactor
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorLargeFactor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Let lam be a real number, sigma a ring hom from Q(lam) to C, g the generator of Q(lam), y = sigma(g) and c = 3011/96 + 581 sqrt(249)/288, about 63.198. If y is not real when Re y > 0 and c <= |y^2 (1 - y^2)|^2, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; with N = |y|^2 and W = (N + 1)^2 - 4 (Re y)^2, |y^2 (1 - y^2)|^2 = N^2 W, and N^2 W >= c puts (Re y, |y|) in the inequalities of the right half-plane criterion or those of the left half-plane criterion in radius form, because c is the maximum of N^2 (4 - N)(3N - 2); c is also the supremum of N^2 W over the non-real y covered by neither criterion (hand derivation). -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. The
frozen half-plane criteria give the trivial list for one conjugate `y = σ lam` in a region:
`Re y > 0`, `y` not real and `3/2 ≤ |y|² - Re y` (`mirrorStep_hits_iff_of_right` of
`MirrorConeCriterion`), and `Re y ≤ 0` with `1 + 2 |y| < 2 |y|³`
(`mirrorStep_hits_iff_of_left` of `MirrorCubicIntegers`).

`mirrorStep_hits_iff_of_large_factor` replaces the two regions by one quantity. Let `σ` be a ring
hom from `ℚ⟮lam⟯` to `ℂ`, `g` the generator, `y = σ g`, and `c = 3011/96 + 581 √249 / 288`. The
hypotheses are that `y` is not real when `Re y > 0`, and `c ≤ |y² (1 - y²)|²`. With `N = |y|²`
and `W = (N + 1)² - 4 (Re y)²`, `|y² (1 - y²)|² = N² W`. The constant `c` is the maximum over
real `t` of `t² (4 - t) (3 t - 2)`, and the core inequality shows that `N² W ≥ c` puts
`(Re y, |y|)` in the inequalities of the right or of the left half-plane criterion.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor

open IntermediateField
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion

/-- `N ^ 2 (4 - N) (3 N - 2) ≤ 3011/96 + 581 √249 / 288` for every real `N`: with `s = √249`,
`N* = (21 + s) / 12` and `N' = (7 - s) / 12`, the difference is
`(N - N*) ^ 2 (3 (N - N') ^ 2 + 17/8 + 7 s / 24 - 3 N' ^ 2)`. -/
private theorem poly_le_const (N : ℝ) :
    N ^ 2 * ((4 - N) * (3 * N - 2)) ≤ 3011 / 96 + 581 * √249 / 288 := by
  have hs : √249 ^ 2 = 249 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √249 := Real.sqrt_nonneg _
  have hlo : (15.77 : ℝ) ≤ √249 := by
    rw [show (15.77 : ℝ) = √(15.77 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hhi : √249 ≤ 15.78 := by
    rw [show (15.78 : ℝ) = √(15.78 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  set s := √249
  set M := (21 + s) / 12
  have key : 3011 / 96 + 581 * s / 288 - N ^ 2 * ((4 - N) * (3 * N - 2))
      = (N - M) ^ 2 * (3 * (N - (7 - s) / 12) ^ 2
          + (17 / 8 + 7 * s / 24 - 3 * ((7 - s) / 12) ^ 2)) := by
    simp only [M]
    linear_combination (-(115 : ℝ) / 1152 - 7 * N / 96 + N ^ 2 / 16 - 7 * s / 3456
      - s * N / 288) * hs
  have hq : 0 ≤ 17 / 8 + 7 * s / 24 - 3 * ((7 - s) / 12) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (N - M), sq_nonneg (N - (7 - s) / 12),
    mul_nonneg (sq_nonneg (N - M)) (sq_nonneg (N - (7 - s) / 12)),
    mul_nonneg (sq_nonneg (N - M)) hq]

/-- Core inequality: with `N = n ^ 2` and `W = (N + 1) ^ 2 - 4 a ^ 2`, if
`N ^ 2 W ≥ 3011/96 + 581 √249 / 288` then `(a, n)` satisfies the inequalities of the right
half-plane criterion or those of the left half-plane criterion. -/
private theorem core_ineq (a n : ℝ) (hn0 : 0 ≤ n)
    (h : 3011 / 96 + 581 * √249 / 288 ≤ (n ^ 2) ^ 2 * ((n ^ 2 + 1) ^ 2 - 4 * a ^ 2)) :
    (0 < a ∧ 3 / 2 ≤ n ^ 2 - a) ∨ (a ≤ 0 ∧ 1 + 2 * n < 2 * n ^ 3) := by
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 2 := ⟨_, rfl⟩
  rw [← hN] at h
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hc31 : (31 : ℝ) < 3011 / 96 + 581 * √249 / 288 := by
    have := Real.sqrt_nonneg 249; linarith
  rcases le_or_gt a 0 with ha | ha
  · right
    refine ⟨ha, ?_⟩
    have h1 : 31 < (N * (N + 1)) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg N]
    have h0 : 0 ≤ N * (N + 1) := by positivity
    have h2 : 11 / 2 < N * (N + 1) := by nlinarith
    have h3 : 189 / 100 < N := by nlinarith
    have h4 : 137 / 100 < n := by nlinarith
    have e : n ^ 3 = n * N := by rw [hN]; ring
    nlinarith
  · left
    refine ⟨ha, ?_⟩
    rw [← hN]
    by_contra hc
    push Not at hc
    rcases le_or_gt N (3 / 2) with hN32 | hN32
    · have hW : (N + 1) ^ 2 - 4 * a ^ 2 ≤ (N + 1) ^ 2 := by nlinarith [sq_nonneg a]
      have h1 : N ^ 2 * ((N + 1) ^ 2 - 4 * a ^ 2) ≤ N ^ 2 * (N + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hW (sq_nonneg N)
      have h2 : N ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hN0 hN32 2
      have h3 : (N + 1) ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : N ^ 2 * (N + 1) ^ 2 ≤ (3 / 2) ^ 2 * (5 / 2) ^ 2 :=
        mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      norm_num at h4
      linarith
    · have hA : 2 * N - 3 < 2 * a := by linarith
      have hA0 : 0 < 2 * N - 3 := by linarith
      have hsq : (2 * N - 3) ^ 2 < (2 * a) ^ 2 := by
        exact pow_lt_pow_left₀ hA hA0.le (by norm_num)
      have hW : (N + 1) ^ 2 - 4 * a ^ 2 < (4 - N) * (3 * N - 2) := by nlinarith
      have hN2 : 0 < N ^ 2 := by positivity
      have h1 := mul_lt_mul_of_pos_left hW hN2
      have hq := poly_le_const N
      linarith

/-- `‖y ^ 2 * (1 - y ^ 2)‖ ^ 2 = N ^ 2 * ((N + 1) ^ 2 - 4 (Re y) ^ 2)` with `N = ‖y‖ ^ 2`. -/
private theorem norm_sq_formula (y : ℂ) :
    ‖y ^ 2 * (1 - y ^ 2)‖ ^ 2 = (‖y‖ ^ 2) ^ 2 * ((‖y‖ ^ 2 + 1) ^ 2 - 4 * y.re ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mul, map_pow, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sq,
    Complex.mul_re, Complex.mul_im]
  ring

/-- **Large-factor theorem.** Let `σ` be a ring hom from `ℚ⟮lam⟯` to `ℂ`, `g` the generator of
`ℚ⟮lam⟯` and `y = σ g`. If `y` is not real when `0 < Re y`, and
`3011/96 + 581 √249 / 288 ≤ ‖σ (g ^ 2 (1 - g ^ 2))‖ ^ 2`, the rational starts reaching `1` or `2`
under `mirrorStep lam` are exactly `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_large_factor {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hne : 0 < (σ (AdjoinSimple.gen ℚ lam)).re → (σ (AdjoinSimple.gen ℚ lam)).im ≠ 0)
    (hbig : (3011 / 96 + 581 * √249 / 288 : ℝ) ≤
      ‖σ (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2))‖ ^ 2)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  have e : σ (AdjoinSimple.gen ℚ lam ^ 2 * (1 - AdjoinSimple.gen ℚ lam ^ 2)) =
      σ (AdjoinSimple.gen ℚ lam) ^ 2 * (1 - σ (AdjoinSimple.gen ℚ lam) ^ 2) := by simp
  rw [e, norm_sq_formula] at hbig
  rcases core_ineq _ _ (norm_nonneg _) hbig with ⟨hre, hm⟩ | ⟨hre, hm⟩
  · exact mirrorStep_hits_iff_of_right σ hre (hne hre) hm q
  · exact MirrorCubicIntegers.mirrorStep_hits_iff_of_left σ hre hm q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeFactor
