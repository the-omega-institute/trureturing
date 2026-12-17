/- GID: D5/S3/Quantum/Analysis/NullConeGravity/DiagonalCurvaturePolynomial
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/DiagonalCurvaturePolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact diagonal curvature polynomial and its simultaneous zero with the scalar-curvature coefficient. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Omega original.

For diagonal powers with sum p and squared sum Q, the supplied
curvature-squared energy coefficients and the scalar curvature coefficient
have a single admissible simultaneous zero.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial

/-- Scalar curvature coefficient C for the sum and squared sum of the powers. -/
def scalarCoefficient (moments : ℝ × ℝ) : ℝ :=
  moments.2 + moments.1 ^ 2 - 2 * moments.1

/-- Normalized energy coefficient F for the same pair of moments. -/
def energyCoefficient (moments : ℝ × ℝ) : ℝ :=
  let p := moments.1
  let Q := moments.2
  p ^ 2 * (p ^ 2 - 12 * p + 18) + (6 - 4 * p) * Q - 9 * Q ^ 2

/-- Exact combination of the two supplied lapse coefficients, factorization on
the scalar-curvature-zero locus and classification of the common zero. -/
theorem diagonal_curvature_polynomial :
    let observe := energyCoefficient
    ∀ moments : ℝ × ℝ,
      let p := moments.1
      let Q := moments.2
      let A := p - Q
      let B := p - 1
      let C := scalarCoefficient moments
      let R2 := -3 * C ^ 2 / 2 + 2 * p * C * (p - 3)
      let Ric2 := -3 * (A ^ 2 + B ^ 2 * Q) / 2 - (p * A - B * Q) * (p - 3)
      observe moments = 2 * R2 + 4 * Ric2 ∧
      observe (p, 2 * p - p ^ 2) = 4 * p * (p - 1) ^ 2 * (3 - 2 * p) ∧
      (0 < p → Q < p ^ 2 →
        (observe moments = 0 ∧ C = 0 ↔ p = 3 / 2 ∧ Q = 3 / 4)) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        p = x + y + z → Q = x ^ 2 + y ^ 2 + z ^ 2 →
        (observe moments = 0 ∧ C = 0 ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 1 / 2)) := by
  dsimp only
  rintro ⟨p, Q⟩
  dsimp only
  have hexpand : energyCoefficient (p, Q) =
      2 * (-3 * scalarCoefficient (p, Q) ^ 2 / 2 +
        2 * p * scalarCoefficient (p, Q) * (p - 3)) +
      4 * (-3 * ((p - Q) ^ 2 + (p - 1) ^ 2 * Q) / 2 -
        (p * (p - Q) - (p - 1) * Q) * (p - 3)) := by
    unfold energyCoefficient scalarCoefficient
    dsimp only
    ring
  have hfactor : energyCoefficient (p, 2 * p - p ^ 2) =
      4 * p * (p - 1) ^ 2 * (3 - 2 * p) := by
    unfold energyCoefficient
    dsimp only
    ring
  have hzero (hp : 0 < p) (hQ : Q < p ^ 2) :
      energyCoefficient (p, Q) = 0 ∧ scalarCoefficient (p, Q) = 0 ↔
        p = 3 / 2 ∧ Q = 3 / 4 := by
    constructor
    · rintro ⟨hF, hC⟩
      have hQvalue : Q = 2 * p - p ^ 2 := by
        change Q + p ^ 2 - 2 * p = 0 at hC
        linarith
      have hprod : 4 * p * (p - 1) ^ 2 * (3 - 2 * p) = 0 := by
        rw [← hfactor, ← hQvalue]
        exact hF
      have hp1 : p ≠ 1 := by
        intro he
        rw [he] at hQvalue hQ
        norm_num at hQvalue hQ
        linarith
      have hlast : 3 - 2 * p = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (by
          exact mul_ne_zero (mul_ne_zero (by norm_num) hp.ne')
            (pow_ne_zero _ (sub_ne_zero.mpr hp1)))
      have hpvalue : p = 3 / 2 := by linarith
      rw [hpvalue] at hQvalue
      exact ⟨hpvalue, by norm_num at hQvalue ⊢; exact hQvalue⟩
    · rintro ⟨rfl, rfl⟩
      norm_num [energyCoefficient, scalarCoefficient]
  refine ⟨hexpand, hfactor, hzero, ?_⟩
  intro x y z hx hy hz hp hQ
  have hp_pos : 0 < p := by linarith
  have hQ_lt : Q < p ^ 2 := by
    rw [hp, hQ]
    nlinarith [mul_pos hx hy, mul_pos hx hz, mul_pos hy hz]
  rw [hzero hp_pos hQ_lt]
  constructor
  · rintro ⟨hpvalue, hQvalue⟩
    have hsum : (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2 = 0 := by
      nlinarith
    have hx0 : (x - 1 / 2) ^ 2 = 0 := by
      linarith only [hsum, sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (z - 1 / 2)]
    have hy0 : (y - 1 / 2) ^ 2 = 0 := by
      linarith only [hsum, sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (z - 1 / 2)]
    have hz0 : (z - 1 / 2) ^ 2 = 0 := by
      linarith only [hsum, sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (z - 1 / 2)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx0),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hy0), sub_eq_zero.mp (sq_eq_zero_iff.mp hz0)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num at hp hQ
    exact ⟨hp, hQ⟩

end D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial
