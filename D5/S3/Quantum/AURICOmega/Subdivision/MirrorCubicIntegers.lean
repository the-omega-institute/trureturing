/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorCubicIntegers
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorCubicIntegers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If lam is an algebraic integer of degree at most 3 whose real conjugates, lam included, are all less than 1, the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list; the proof sorts the conjugates by the coefficients of the minimal polynomial over Z: a real conjugate below -1 in degree two and in the totally real cubic case, the right half-plane criterion or the closed left half-plane criterion for a non-real pair, the left half-plane being reached through the radius form 1 + 2|y| < 2|y|^3 or through the polynomial X^3 + X^2 - 1, which is the only cubic left over; every root of the minimal polynomial over Z of an algebraic integer lam in a field of characteristic zero is the image of lam under an embedding of Q(lam). -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConeCriterion
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` has the trivial list: the rational
starts reaching `1` or `2` are `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. The
frozen criteria give the trivial list for one conjugate `y = σ lam` in a region: a real `y < -1`
(`mirrorStep_hits_iff`), a non-real `y` with `Re y > 0` and `3/2 ≤ |y|² - Re y`
(`mirrorStep_hits_iff_of_right`), and `Re y ≤ 0` with two polynomial inequalities in `Re y`,
`Im y` and `|y|` (`mirrorStep_hits_iff_of_re_nonpos`).

`mirrorStep_hits_iff_of_cubic` states the trivial list for a whole class of multipliers: algebraic
integers of degree at most `3` whose real conjugates are all below `1`. Write
`P = X³ - e₁ X² + e₂ X - e₃` for the minimal polynomial over `ℤ` and `0 < lam < 1`. Degree one is
impossible and degree two gives a real conjugate below `-1`. In degree three
`P = (X - lam) (X² - 2 x X + N)` with `x = (e₁ - lam) / 2` and `N = e₃ / lam`. Two real roots
have product `N` with `|N| > 1`, so one of them lies below `-1`. A non-real pair `y` has
`Re y = x` and `|y|² = N`; for `x > 0` either `N - x ≥ 3/2` or the integers `e₁, e₂, e₃` admit
no value (case A), and for `x ≤ 0` either `1 + 2 |y| < 2 |y|³`, handled by
`mirrorStep_hits_iff_of_left`, or `P = X³ + X² - 1` (case B), whose complex roots satisfy the two
inequalities of the closed left half-plane criterion directly.

`exists_emb` turns a root of the minimal polynomial over `ℤ` into an embedding of `ℚ⟮lam⟯`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers

open IntermediateField Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! ### Case A: a non-real pair in the right half-plane close to the origin -/

/-- In case A the coefficients are bounded: `0 < e₁ < 5`, `0 < e₃ < 4` and `0 < e₂ < 8`. -/
private theorem caseA_bounds (lam : ℝ) (e1 e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0)
    (hX : lam < e1) (hN : (e1 - lam) ^ 2 / 4 < lam ^ 2 - e1 * lam + e2)
    (hA : lam ^ 2 - e1 * lam + e2 - (e1 - lam) / 2 < 3 / 2) :
    0 < e1 ∧ e1 < 5 ∧ 0 < e3 ∧ e3 < 4 ∧ 0 < e2 ∧ e2 < 8 := by
  set X : ℝ := (e1 - lam) / 2 with hXdef
  set N : ℝ := lam ^ 2 - e1 * lam + e2 with hNdef
  have hX0 : 0 < X := by rw [hXdef]; linarith
  have hNe : lam * N = e3 := by rw [hNdef]; linarith
  have hXN : X ^ 2 < N := by rw [hXdef]; linarith
  have hXb : X < 183 / 100 := by nlinarith
  have hNb : N < 333 / 100 := by linarith
  have hN0 : 0 < N := by nlinarith
  have he1u : (e1 : ℝ) < 5 := by linarith
  have he1l : (0 : ℝ) < e1 := by linarith
  have he3u : (e3 : ℝ) < 4 := by nlinarith
  have he3l : (0 : ℝ) < e3 := by nlinarith
  have he2 : (e2 : ℝ) = N + lam * (e1 - lam) := by rw [hNdef]; ring
  have he2u : (e2 : ℝ) < 8 := by nlinarith
  have he2l : (0 : ℝ) < e2 := by nlinarith
  have a1 : e1 < 5 := by exact_mod_cast he1u
  have a2 : 0 < e1 := by exact_mod_cast he1l
  have a3 : e3 < 4 := by exact_mod_cast he3u
  have a4 : 0 < e3 := by exact_mod_cast he3l
  have a5 : e2 < 8 := by exact_mod_cast he2u
  have a6 : 0 < e2 := by exact_mod_cast he2l
  exact ⟨a2, a1, a4, a3, a6, a5⟩

private theorem caseA_1 (lam : ℝ) (e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - 1 * lam ^ 2 + e2 * lam - e3 = 0)
    (hN : (1 - lam) ^ 2 / 4 < lam ^ 2 - 1 * lam + e2)
    (hA : lam ^ 2 - 1 * lam + e2 - (1 - lam) / 2 < 3 / 2)
    (a3 : 0 < e3) (a4 : e3 < 4) (a5 : 0 < e2) (a6 : e2 < 8) : False := by
  interval_cases e3 <;> interval_cases e2 <;> push_cast at * <;>
    nlinarith [sq_nonneg (lam - 1), mul_pos h0 h0, mul_pos (sub_pos.2 h1) h0]

private theorem caseA_2 (lam : ℝ) (e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - 2 * lam ^ 2 + e2 * lam - e3 = 0)
    (hN : (2 - lam) ^ 2 / 4 < lam ^ 2 - 2 * lam + e2)
    (hA : lam ^ 2 - 2 * lam + e2 - (2 - lam) / 2 < 3 / 2)
    (a3 : 0 < e3) (a4 : e3 < 4) (a5 : 0 < e2) (a6 : e2 < 8) : False := by
  interval_cases e3 <;> interval_cases e2 <;> push_cast at * <;>
    nlinarith [sq_nonneg (lam - 1), mul_pos h0 h0, mul_pos (sub_pos.2 h1) h0]

private theorem caseA_3 (lam : ℝ) (e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - 3 * lam ^ 2 + e2 * lam - e3 = 0)
    (hN : (3 - lam) ^ 2 / 4 < lam ^ 2 - 3 * lam + e2)
    (hA : lam ^ 2 - 3 * lam + e2 - (3 - lam) / 2 < 3 / 2)
    (a3 : 0 < e3) (a4 : e3 < 4) (a5 : 0 < e2) (a6 : e2 < 8) : False := by
  interval_cases e3 <;> interval_cases e2 <;> push_cast at * <;>
    nlinarith [sq_nonneg (lam - 1), mul_pos h0 h0, mul_pos (sub_pos.2 h1) h0]

private theorem caseA_4 (lam : ℝ) (e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - 4 * lam ^ 2 + e2 * lam - e3 = 0)
    (hN : (4 - lam) ^ 2 / 4 < lam ^ 2 - 4 * lam + e2)
    (hA : lam ^ 2 - 4 * lam + e2 - (4 - lam) / 2 < 3 / 2)
    (a3 : 0 < e3) (a4 : e3 < 4) (a5 : 0 < e2) (a6 : e2 < 8) : False := by
  interval_cases e3 <;> interval_cases e2 <;> push_cast at * <;>
    nlinarith [sq_nonneg (lam - 1), mul_pos h0 h0, mul_pos (sub_pos.2 h1) h0]

/-- Case A is impossible: a root `lam ∈ (0, 1)` of `X³ - e₁ X² + e₂ X - e₃` whose other two roots
are non-real with `X = (e₁ - lam) / 2 > 0` and `N - X < 3/2` does not exist. -/
private theorem caseA (lam : ℝ) (e1 e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0)
    (hX : lam < e1) (hN : (e1 - lam) ^ 2 / 4 < lam ^ 2 - e1 * lam + e2)
    (hA : lam ^ 2 - e1 * lam + e2 - (e1 - lam) / 2 < 3 / 2) : False := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := caseA_bounds lam e1 e2 e3 h0 h1 hcub hX hN hA
  interval_cases e1 <;> push_cast at hcub hN hA
  · exact caseA_1 lam e2 e3 h0 h1 hcub hN hA b3 b4 b5 b6
  · exact caseA_2 lam e2 e3 h0 h1 hcub hN hA b3 b4 b5 b6
  · exact caseA_3 lam e2 e3 h0 h1 hcub hN hA b3 b4 b5 b6
  · exact caseA_4 lam e2 e3 h0 h1 hcub hN hA b3 b4 b5 b6

/-! ### Case B: a non-real pair in the left half-plane of small norm -/

/-- In case B the coefficients are bounded: `e₃ = 1`, `-2 ≤ e₁ ≤ 0` and `-3 ≤ e₂ ≤ 1`. -/
private theorem caseB_bounds (lam : ℝ) (e1 e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0)
    (hX : (e1 : ℝ) ≤ lam) (hN : (e1 - lam) ^ 2 / 4 < lam ^ 2 - e1 * lam + e2)
    (u : ℝ) (hu : 0 ≤ u) (hu2 : u ^ 2 = lam ^ 2 - e1 * lam + e2) (hB : 2 * u ^ 3 ≤ 1 + 2 * u) :
    e3 = 1 ∧ -2 ≤ e1 ∧ e1 ≤ 0 ∧ -3 ≤ e2 ∧ e2 ≤ 1 := by
  set X : ℝ := (e1 - lam) / 2 with hXdef
  set N : ℝ := lam ^ 2 - e1 * lam + e2 with hNdef
  have hNe : lam * N = e3 := by rw [hNdef]; linarith
  have hXN : X ^ 2 < N := by rw [hXdef]; linarith
  have hu6 : u < 6 / 5 := by nlinarith [sq_nonneg (u - 6/5)]
  have hNb : N < 36 / 25 := by nlinarith
  have hN0 : 0 < N := by nlinarith
  have hXb : -(6 / 5) < X := by nlinarith
  have he3u : (e3 : ℝ) < 2 := by nlinarith
  have he3l : (0 : ℝ) < e3 := by nlinarith
  have he1u : (e1 : ℝ) < 1 := by linarith
  have he1l : (-3 : ℝ) < e1 := by linarith
  have he2 : (e2 : ℝ) = N + lam * (e1 - lam) := by rw [hNdef]; ring
  have he2u : (e2 : ℝ) < 2 := by nlinarith
  have he2l : (-4 : ℝ) < e2 := by nlinarith
  have a1 : e3 < 2 := by exact_mod_cast he3u
  have a2 : 0 < e3 := by exact_mod_cast he3l
  have a3 : e1 < 1 := by exact_mod_cast he1u
  have a4 : -3 < e1 := by exact_mod_cast he1l
  have a5 : e2 < 2 := by exact_mod_cast he2u
  have a6 : -4 < e2 := by exact_mod_cast he2l
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Case B leaves only `X³ + X² - 1`: a root `lam ∈ (0, 1)` of `X³ - e₁ X² + e₂ X - e₃` whose
other two roots are non-real with `X ≤ 0` and norm `u` with `2 u³ ≤ 1 + 2 u` forces
`(e₁, e₂, e₃) = (-1, 0, 1)`. -/
private theorem caseB (lam : ℝ) (e1 e2 e3 : ℤ) (h0 : 0 < lam) (h1 : lam < 1)
    (hcub : lam ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0)
    (hX : (e1 : ℝ) ≤ lam) (hN : (e1 - lam) ^ 2 / 4 < lam ^ 2 - e1 * lam + e2)
    (u : ℝ) (hu : 0 ≤ u) (hu2 : u ^ 2 = lam ^ 2 - e1 * lam + e2) (hB : 2 * u ^ 3 ≤ 1 + 2 * u) :
    e1 = -1 ∧ e2 = 0 ∧ e3 = 1 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := caseB_bounds lam e1 e2 e3 h0 h1 hcub hX hN u hu hu2 hB
  subst b1
  have hu6 : u < 6 / 5 := by nlinarith [sq_nonneg (u - 6/5)]
  interval_cases e1 <;> interval_cases e2 <;> simp <;> push_cast at * <;>
    nlinarith [sq_nonneg (lam - 1), mul_pos h0 h0, mul_pos (sub_pos.2 h1) h0]

/-! ### The two inequalities of the closed left half-plane criterion -/

/-- The third-order inequality in the coordinates of `τ = 1/y`: `ρ = ‖τ‖`, `a = Re τ ∈ [-ρ, 0]`.
-/
private theorem tau_h3 (a ρ : ℝ) (hρ0 : 0 ≤ ρ) (ha0 : a ≤ 0) (haρ : -ρ ≤ a)
    (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) :
    ρ ^ 3 + (2 + 3 * a) * ρ ^ 2 < (1 + a) * (2 + 4 * a ^ 2) := by
  have hρ : ρ < 21 / 25 := by nlinarith [sq_nonneg (ρ - 21 / 25)]
  set n := ρ ^ 2 with hndef
  set t := -a with ht
  have ht0 : 0 ≤ t := by linarith
  have htρ : t ≤ ρ := by linarith
  have hG : 0 < 2 - 2 * n - ρ * n := by
    have : ρ ^ 3 = ρ * n := by rw [hndef]; ring
    linarith
  have hgoal : (1 + a) * (2 + 4 * a ^ 2) - (ρ ^ 3 + (2 + 3 * a) * ρ ^ 2)
      = (2 - 2 * n - ρ * n) - t * (2 - 4 * t + 4 * t ^ 2 - 3 * n) := by
    rw [ht, hndef]; ring
  suffices 0 < (2 - 2 * n - ρ * n) - t * (2 - 4 * t + 4 * t ^ 2 - 3 * n) by linarith
  rcases le_or_gt 2 (3 * n) with h3 | h3
  · have ht1 : t < 1 := by linarith
    have : 2 - 4 * t + 4 * t ^ 2 - 3 * n ≤ 0 := by nlinarith
    nlinarith
  · have hρ56 : ρ < 5 / 6 := by nlinarith
    have hGb : 2 - 2 * n - ρ * n ≥ 2 - 2 * n - 5 / 6 * n := by
      have : 0 ≤ n := by positivity
      nlinarith
    have ht56 : t < 5 / 6 := by linarith
    have hu : 0 < 2 - 3 * n := by linarith
    nlinarith [mul_pos hu (show (0 : ℝ) < 17 / 18 - t by linarith),
      mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ 1 - t by linarith)]

/-- The radius form: a point `X + Y i` of norm `u` with `X ≤ 0` and `1 + 2 u < 2 u³` satisfies
the two inequalities of the closed left half-plane criterion. -/
private theorem left_K (u X Y : ℝ) (hu : 0 ≤ u) (hX : X ≤ 0) (hY : X ^ 2 + Y ^ 2 = u ^ 2)
    (hK : 1 + 2 * u < 2 * u ^ 3) :
    Y ^ 2 < u ^ 4 + X * u ^ 2 ∧
      u ^ 3 + 2 * u ^ 4 + 3 * X * u ^ 2
        < 2 * u ^ 6 + 2 * X * u ^ 4 + 4 * X ^ 2 * u ^ 2 + 4 * X ^ 3 := by
  have hu76 : 7 / 6 < u := by nlinarith [sq_nonneg (u - 7 / 6), sq_nonneg u]
  have hu0 : 0 < u := by linarith
  have hXu : -u ≤ X := by nlinarith [sq_nonneg Y]
  refine ⟨?_, ?_⟩
  · -- `0 < N (N - 1) + X (N + X)` with `N = u²`
    rcases le_or_gt (u ^ 2) 4 with hN4 | hN4
    · nlinarith [sq_nonneg (2 * X + u ^ 2), sq_nonneg Y]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X + u) (by linarith : (0 : ℝ) ≤ -X),
        sq_nonneg Y]
  · set ρ := 1 / u with hρ
    set a := X / u ^ 2 with ha
    have hρ0 : 0 ≤ ρ := by positivity
    have hu3 : 0 < u ^ 3 := by positivity
    have hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2 := by
      rw [hρ]
      have e : (1 / u) ^ 3 + 2 * (1 / u) ^ 2 = (1 + 2 * u) / u ^ 3 := by field_simp
      rw [e, div_lt_iff₀ hu3]; linarith
    have ha0 : a ≤ 0 := by rw [ha]; exact div_nonpos_of_nonpos_of_nonneg hX (sq_nonneg u)
    have haρ : -ρ ≤ a := by
      rw [ha, hρ, le_div_iff₀ (by positivity)]
      have : -(1 / u) * u ^ 2 = -u := by field_simp
      linarith
    have h := tau_h3 a ρ hρ0 ha0 haρ hτ
    have hu6 : 0 < u ^ 6 := by positivity
    have e1 : (ρ ^ 3 + (2 + 3 * a) * ρ ^ 2) * u ^ 6 = u ^ 3 + 2 * u ^ 4 + 3 * X * u ^ 2 := by
      rw [hρ, ha]; field_simp; ring
    have e2 : (1 + a) * (2 + 4 * a ^ 2) * u ^ 6
        = 2 * u ^ 6 + 2 * X * u ^ 4 + 4 * X ^ 2 * u ^ 2 + 4 * X ^ 3 := by
      rw [ha]; field_simp; ring
    rw [← e1, ← e2]
    exact mul_lt_mul_of_pos_right h hu6

/-- The complex roots `X + Y i` of `X³ + X² - 1` (norm `u`, `X = -(1 + lam) / 2` for the real
root `lam`) satisfy the two inequalities of the closed left half-plane criterion. -/
private theorem left_B (lam u X Y : ℝ) (hl : lam ^ 3 + lam ^ 2 = 1) (h0 : 0 < lam)
    (hXd : X = -(1 + lam) / 2) (hu : 0 ≤ u) (hu2 : u ^ 2 = lam ^ 2 + lam)
    (hY : X ^ 2 + Y ^ 2 = u ^ 2) :
    Y ^ 2 < u ^ 4 + X * u ^ 2 ∧
      u ^ 3 + 2 * u ^ 4 + 3 * X * u ^ 2
        < 2 * u ^ 6 + 2 * X * u ^ 4 + 4 * X ^ 2 * u ^ 2 + 4 * X ^ 3 := by
  have hl1 : 3 / 4 < lam := by nlinarith [sq_nonneg (lam - 3 / 4)]
  have hl2 : lam < 19 / 25 := by nlinarith [sq_nonneg (lam - 19 / 25)]
  have hu65 : u < 6 / 5 := by nlinarith
  have hu1 : 1 < u := by nlinarith
  have hu3 : u ^ 3 = u * (lam ^ 2 + lam) := by rw [← hu2]; ring
  have hu4 : u ^ 4 = (lam ^ 2 + lam) ^ 2 := by rw [← hu2]; ring
  have hu6 : u ^ 6 = (lam ^ 2 + lam) ^ 3 := by rw [← hu2]; ring
  have hY2 : Y ^ 2 = lam ^ 2 + lam - X ^ 2 := by linarith
  subst hXd
  rw [hu3, hu4, hu6, hu2, hY2]
  constructor
  · nlinarith
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 6 / 5 - u)
      (by positivity : (0 : ℝ) < lam ^ 2 + lam)]

/-- **Left half-plane, radius form.** If `σ lam` lies in the closed left half-plane and its norm
`u` satisfies `1 + 2 u < 2 u³`, the rational starts reaching `1` or `2` under `mirrorStep lam`
are exactly `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_left {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0)
    (hn : 1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  have hY : (σ (AdjoinSimple.gen ℚ lam)).re ^ 2 + (σ (AdjoinSimple.gen ℚ lam)).im ^ 2
      = ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨h2, h3⟩ := left_K _ _ _ (norm_nonneg _) hre hY hn
  exact MirrorOneDiscExact.mirrorStep_hits_iff_of_re_nonpos σ hre h2 h3 q

/-! ### Roots and embeddings -/

/-- Every root `y` in a field `F` of characteristic zero of the minimal polynomial over `ℤ` of an
algebraic integer `lam` is the image of `lam` under an embedding of `ℚ⟮lam⟯` into `F`. -/
theorem exists_emb {lam : ℝ} (hint : IsIntegral ℤ lam) {F : Type*} [Field F] [Algebra ℚ F]
    (y : F) (hy : aeval y (minpoly ℤ lam) = 0) :
    ∃ σ : ℚ⟮lam⟯ →+* F, σ (AdjoinSimple.gen ℚ lam) = y := by
  have hintQ : IsIntegral ℚ lam := hint.tower_top
  have hmin : minpoly ℚ lam = (minpoly ℤ lam).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmem : y ∈ (minpoly ℚ lam).aroots F := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hintQ, ?_⟩
    rw [hmin, aeval_map_algebraMap]; exact hy
  exact ⟨((algHomAdjoinIntegralEquiv ℚ hintQ).symm ⟨y, hmem⟩ : ℚ⟮lam⟯ →ₐ[ℚ] F),
    by rw [RingHom.coe_coe, algHomAdjoinIntegralEquiv_symm_apply_gen]⟩

/-! ### The main theorem -/

/-- Shorthand for the conclusion of the criteria. -/
private abbrev Triv (lam : ℝ) (q : ℚ) : Prop :=
  (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
    q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- **Cubic integers.** If `lam` is an algebraic integer of degree at most `3` and every real
conjugate of `lam` (every image under an embedding `ℚ⟮lam⟯ →+* ℝ`, `lam` itself included) is less
than `1`, the rational starts reaching `1` or `2` under `mirrorStep lam` are exactly `q = 1` and
the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_cubic {lam : ℝ} (hint : IsIntegral ℤ lam)
    (hdeg : (minpoly ℚ lam).natDegree ≤ 3)
    (hreal : ∀ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) < 1) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | h0
  · exact mirrorStep_hits_iff (Or.inl hl) q
  set P := minpoly ℤ lam with hPdef
  have hmon : P.Monic := minpoly.monic hint
  have hmin : minpoly ℚ lam = P.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hd : P.natDegree ≤ 3 := by rw [hmin, hmon.natDegree_map] at hdeg; exact hdeg
  have hdpos : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hroot : ∀ y : ℝ, aeval y P = 0 → y < 1 := fun y hy => by
    obtain ⟨σ, hσ⟩ := exists_emb hint y hy
    rw [← hσ]; exact hreal σ
  have hneg : ∀ y : ℝ, aeval y P = 0 → y < -1 → Triv lam q := fun y hy hy1 => by
    obtain ⟨σ, hσ⟩ := exists_emb hint y hy
    exact mirrorStep_hits_iff (Or.inr ⟨σ, hσ ▸ hy1⟩) q
  have hlam0 : aeval lam P = 0 := minpoly.aeval ℤ lam
  have h1 : lam < 1 := hroot lam hlam0
  have hev : ∀ {R : Type} [CommRing R] (y : R), aeval y P = (P.coeff 0 : R)
      + (P.coeff 1 : R) * y + (P.coeff 2 : R) * y ^ 2 + (P.coeff 3 : R) * y ^ 3 := fun y => by
    rw [aeval_eq_sum_range' (n := 4) (by omega)]
    simp [Finset.sum_range_succ, zsmul_eq_mul]
  have hlead : P.coeff P.natDegree = 1 := hmon.coeff_natDegree
  have hl := hlam0
  rw [hev] at hl
  obtain hd' | hd' | hd' : P.natDegree = 1 ∨ P.natDegree = 2 ∨ P.natDegree = 3 := by omega
  · -- degree one: `lam` is an integer
    exfalso
    rw [hd'] at hlead
    have h2 : P.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h3 : P.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hlead, h2, h3] at hl
    push_cast at hl
    have a : (0 : ℝ) < -P.coeff 0 := by linarith
    have b : (-P.coeff 0 : ℝ) < 1 := by linarith
    have a' : (0 : ℤ) < -P.coeff 0 := by exact_mod_cast a
    have b' : (-P.coeff 0 : ℤ) < 1 := by exact_mod_cast b
    omega
  · -- degree two: the other root is real and below `-1`
    rw [hd'] at hlead
    have h3 : P.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hlead, h3] at hl
    push_cast at hl
    set c0 := P.coeff 0
    set c1 := P.coeff 1
    have hy : aeval (-c1 - lam : ℝ) P = 0 := by
      rw [hev, hlead, h3]; push_cast; linear_combination hl
    have hc0 : c0 ≠ 0 := by
      intro h0'
      rw [h0'] at hl; push_cast at hl
      have : lam = -c1 := by
        have : lam * (lam + c1) = 0 := by linear_combination hl
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      have a : (0 : ℝ) < -c1 := by linarith
      have b : (-c1 : ℝ) < 1 := by linarith
      have a' : (0 : ℤ) < -c1 := by exact_mod_cast a
      have b' : (-c1 : ℤ) < 1 := by exact_mod_cast b
      omega
    have hy1 := hroot _ hy
    have hprod : lam * (-c1 - lam) = c0 := by linear_combination -hl
    refine hneg _ hy ?_
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · have : (c0 : ℝ) ≤ -1 := by exact_mod_cast (show c0 ≤ -1 by omega)
      nlinarith
    · have : (1 : ℝ) ≤ c0 := by exact_mod_cast (show 1 ≤ c0 by omega)
      nlinarith
  · -- degree three
    rw [hd'] at hlead
    rw [hlead] at hl
    obtain ⟨e1, he1⟩ : ∃ e : ℤ, P.coeff 2 = -e := ⟨-P.coeff 2, by ring⟩
    obtain ⟨e2, he2⟩ : ∃ e : ℤ, P.coeff 1 = e := ⟨P.coeff 1, rfl⟩
    obtain ⟨e3, he3⟩ : ∃ e : ℤ, P.coeff 0 = -e := ⟨-P.coeff 0, by ring⟩
    have hP : ∀ {R : Type} [CommRing R] (y : R),
        aeval y P = y ^ 3 - (e1 : R) * y ^ 2 + (e2 : R) * y - (e3 : R) := by
      intro R _ y
      rw [hev, hlead, he1, he2, he3]; push_cast; ring
    have hcub : lam ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0 := by rw [← hP]; exact hlam0
    have he3ne : e3 ≠ 0 := by
      intro h
      rw [h] at hcub
      push_cast at hcub
      have hq : lam ^ 2 - e1 * lam + e2 = 0 := by
        have : lam * (lam ^ 2 - e1 * lam + e2) = 0 := by linear_combination hcub
        exact (mul_eq_zero.1 this).resolve_left h0.ne'
      have hmq : (X ^ 2 - C e1 * X + C e2 : ℤ[X]).Monic := by monicity!
      have hle := minpoly.min ℤ lam hmq (by simp; linear_combination hq)
      have hdq : (X ^ 2 - C e1 * X + C e2 : ℤ[X]).degree ≤ 2 := by compute_degree!
      have := hle.trans hdq
      rw [← hPdef, degree_eq_natDegree hmon.ne_zero, hd'] at this
      exact absurd this (by decide)
    set X : ℝ := (e1 - lam) / 2 with hXdef
    set N : ℝ := lam ^ 2 - e1 * lam + e2 with hNdef
    have hNe : lam * N = e3 := by rw [hNdef]; linarith
    rcases le_or_gt N (X ^ 2) with hΔ | hΔ
    · -- two further real roots; their product `N` has `|N| > 1`
      set Y := Real.sqrt (X ^ 2 - N) with hYdef
      have hY : Y ^ 2 = X ^ 2 - N := Real.sq_sqrt (by linarith)
      have hQ : ∀ y : ℝ, (y - X) ^ 2 = Y ^ 2 → aeval y P = 0 := by
        intro y hy
        rw [hP]
        rw [hXdef] at hy hY
        rw [hNdef] at hY
        linear_combination (y - lam) * hy + (y - lam) * hY + hcub
      have hy1 := hQ (X + Y) (by ring)
      have hy2 := hQ (X - Y) (by ring)
      have r1 := hroot _ hy1
      have r2 := hroot _ hy2
      have hprod : (X + Y) * (X - Y) = N := by linear_combination -hY
      by_cases c1 : X + Y < -1
      · exact hneg _ hy1 c1
      by_cases c2 : X - Y < -1
      · exact hneg _ hy2 c2
      exfalso
      push Not at c1 c2
      have hN2 : N ^ 2 ≤ 1 := by
        rw [← hprod]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ X + Y + 1)
          (by linarith : (0:ℝ) ≤ 1 - (X + Y)), mul_nonneg (by linarith : (0:ℝ) ≤ X - Y + 1)
          (by linarith : (0:ℝ) ≤ 1 - (X - Y))]
      have he3sq : (1 : ℝ) ≤ (e3 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ e3 ^ 2 := by nlinarith [sq_pos_of_ne_zero he3ne]
        exact_mod_cast this
      rw [← hNe] at he3sq
      nlinarith [mul_pos h0 h0]
    · -- a non-real pair `y = X ± Y i` with `|y|² = N`
      set Y := Real.sqrt (N - X ^ 2) with hYdef
      have hY : Y ^ 2 = N - X ^ 2 := Real.sq_sqrt (by linarith)
      have hY0 : 0 < Y := Real.sqrt_pos.2 (by linarith)
      set y : ℂ := (X : ℂ) + (Y : ℂ) * Complex.I with hydef
      have hyQ : (y - X) ^ 2 = -(Y : ℂ) ^ 2 := by
        rw [hydef]; ring_nf; rw [Complex.I_sq]; ring
      have hy : aeval y P = 0 := by
        rw [hP]
        have hY' : (Y : ℂ) ^ 2 = (N : ℂ) - (X : ℂ) ^ 2 := by exact_mod_cast hY
        have hcub' : (lam : ℂ) ^ 3 - e1 * lam ^ 2 + e2 * lam - e3 = 0 := by exact_mod_cast hcub
        have hX' : (X : ℂ) = ((e1 : ℂ) - lam) / 2 := by rw [hXdef]; push_cast; ring
        have hN' : (N : ℂ) = (lam : ℂ) ^ 2 - e1 * lam + e2 := by rw [hNdef]; push_cast; ring
        rw [hN', hX'] at hY'
        rw [hX'] at hyQ
        linear_combination (y - lam) * hyQ - (y - lam) * hY' + hcub'
      obtain ⟨σ, hσ⟩ := exists_emb hint y hy
      have hre : y.re = X := by simp [hydef]
      have him : y.im = Y := by simp [hydef]
      have hn2 : ‖y‖ ^ 2 = N := by
        rw [Complex.sq_norm, hydef, Complex.normSq_add_mul_I]; linarith
      rw [← hσ] at hre him hn2
      have hYn : (σ (AdjoinSimple.gen ℚ lam)).re ^ 2 + (σ (AdjoinSimple.gen ℚ lam)).im ^ 2
          = ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rcases lt_or_ge 0 X with hX0 | hX0
      · -- case R, or case A, which is impossible
        by_cases hR : 3 / 2 ≤ N - X
        · exact MirrorConeCriterion.mirrorStep_hits_iff_of_right σ (hre ▸ hX0)
            (him ▸ hY0.ne') (by rw [hn2, hre]; exact hR) q
        · exfalso
          push Not at hR
          refine caseA lam e1 e2 e3 h0 h1 hcub ?_ ?_ ?_
          · rw [hXdef] at hX0; linarith
          · rw [hXdef] at hΔ; linarith
          · rw [hXdef, hNdef] at hR; linarith
      · have hre0 : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0 := hre ▸ hX0
        by_cases hK : 1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖
            < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3
        · -- case K
          exact mirrorStep_hits_iff_of_left σ hre0 hK q
        · -- case B: `P = X³ + X² - 1`
          push Not at hK
          obtain ⟨r1, r2, r3⟩ := caseB lam e1 e2 e3 h0 h1 hcub (by rw [hXdef] at hX0; linarith)
            (by rw [hXdef] at hΔ; linarith) _ (norm_nonneg _) (by rw [hn2]) hK
          subst r1 r2 r3
          push_cast at hcub hXdef hNdef
          have hl3 : lam ^ 3 + lam ^ 2 = 1 := by linarith
          obtain ⟨h2, h3⟩ := left_B lam _ _ _ hl3 h0 (by rw [hre, hXdef]; ring) (norm_nonneg _)
            (by rw [hn2, hNdef]; ring) hYn
          exact MirrorOneDiscExact.mirrorStep_hits_iff_of_re_nonpos σ hre0 h2 h3 q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorCubicIntegers
