/- GID: D5/S3/QuadraticForms/RationalTriangleExcess
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/RationalTriangleExcess
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Determine the rational values of the triangle excess on rational unit spheres. -/

import D5.S3.Quantum.AURICOmega.RationalUnitTripleGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

/-! For unit vectors `a`, `b`, `c` put `D = 1 + a·b + b·c + c·a` and let `Δ` be their Gram
determinant. The quotient `Δ / D ^ 2` is the squared tangent of half the angle excess of the
spherical triangle. This module determines which rational numbers it takes at rational points,
in every dimension from the two-sphere on. The index `n` counts coordinates. -/

namespace D5.S3.QuadraticForms.RationalTriangleExcess

open Matrix
open D5.S3.Quantum.AURICOmega.RationalUnitTripleGram (rationalFiveCoordinateUnitTriple)
open D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint (four_rational_squares)

/-- The denominator `D = 1 + a·b + b·c + c·a` of the half-excess tangent. -/
def triD {n : ℕ} (a b c : Fin n → ℚ) : ℚ := 1 + a ⬝ᵥ b + b ⬝ᵥ c + c ⬝ᵥ a

/-- The Gram determinant of three vectors. -/
def triGram {n : ℕ} (a b c : Fin n → ℚ) : ℚ :=
  Matrix.det !![a ⬝ᵥ a, a ⬝ᵥ b, a ⬝ᵥ c; b ⬝ᵥ a, b ⬝ᵥ b, b ⬝ᵥ c; c ⬝ᵥ a, c ⬝ᵥ b, c ⬝ᵥ c]

/-- The values of `Δ / D ^ 2` over all triples of rational unit vectors with `n` coordinates
and `D ≠ 0`. Degenerate triples are included. -/
def excessValues (n : ℕ) : Set ℚ :=
  {t | ∃ a b c : Fin n → ℚ, a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ c ⬝ᵥ c = 1 ∧ triD a b c ≠ 0 ∧
    t = triGram a b c / triD a b c ^ 2}

/-- The Gram determinant of unit vectors in terms of the three inner products. -/
private theorem triGram_unit {n : ℕ} {a b c : Fin n → ℚ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hc : c ⬝ᵥ c = 1) :
    triGram a b c = 1 + 2 * (a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)
      - (a ⬝ᵥ b) ^ 2 - (a ⬝ᵥ c) ^ 2 - (b ⬝ᵥ c) ^ 2 := by
  rw [triGram, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ha, hb, hc, dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm c b]
  ring

private theorem dot_sq_le {n : ℕ} (u v : Fin n → ℚ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Appending a zero coordinate keeps every value. -/
private theorem excessValues_mono : Monotone excessValues := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro t ⟨a, b, c, ha, hb, hc, hD, rfl⟩
  have h (u v : Fin n → ℚ) : vecCons 0 u ⬝ᵥ vecCons 0 v = u ⬝ᵥ v := by
    rw [cons_dotProduct_cons]; simp
  refine ⟨vecCons 0 a, vecCons 0 b, vecCons 0 c, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [triD, triGram, h, ha, hb, hc]
  exact hD

/-- Stereographic coordinates: two orthogonal rational vectors `p`, `q` with `n` coordinates
give the value `|p|² |q|²` on the unit sphere with `n + 1` coordinates. -/
private theorem mem_of_orthogonal {n : ℕ} (p q : Fin n → ℚ) (h : p ⬝ᵥ q = 0) :
    (p ⬝ᵥ p) * (q ⬝ᵥ q) ∈ excessValues (n + 1) := by
  have nonneg (u : Fin n → ℚ) : 0 ≤ u ⬝ᵥ u :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hp : 1 + p ⬝ᵥ p ≠ 0 := by linarith [nonneg p]
  have hq : 1 + q ⬝ᵥ q ≠ 0 := by linarith [nonneg q]
  let s (u : Fin n → ℚ) : Fin (n + 1) → ℚ :=
    vecCons ((1 - u ⬝ᵥ u) / (1 + u ⬝ᵥ u)) ((2 / (1 + u ⬝ᵥ u)) • u)
  let e : Fin (n + 1) → ℚ := vecCons 1 0
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hes (u : Fin n → ℚ) : e ⬝ᵥ s u = (1 - u ⬝ᵥ u) / (1 + u ⬝ᵥ u) := by
    simp [e, s]
  have hs (u v : Fin n → ℚ) : s u ⬝ᵥ s v =
      (1 - u ⬝ᵥ u) / (1 + u ⬝ᵥ u) * ((1 - v ⬝ᵥ v) / (1 + v ⬝ᵥ v)) +
        2 / (1 + u ⬝ᵥ u) * (2 / (1 + v ⬝ᵥ v) * (u ⬝ᵥ v)) := by
    simp only [s, cons_dotProduct_cons, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hsp : s p ⬝ᵥ s p = 1 := by rw [hs]; field_simp; ring
  have hsq : s q ⬝ᵥ s q = 1 := by rw [hs]; field_simp; ring
  have hD : triD e (s p) (s q) = 4 / ((1 + p ⬝ᵥ p) * (1 + q ⬝ᵥ q)) := by
    rw [triD, dotProduct_comm (s q) e, hes, hes, hs, h]
    field_simp
    ring
  refine ⟨e, s p, s q, he, hsp, hsq, ?_, ?_⟩
  · rw [hD]
    exact div_ne_zero four_ne_zero (mul_ne_zero hp hq)
  · rw [hD, triGram_unit he hsp hsq, hes, hes, hs, h]
    field_simp
    ring

/-- Every sum of three rational squares is `|p|² |q|²` for orthogonal rational vectors `p`, `q`
in three-space, hence a value on the three-sphere. -/
private theorem sum_three_squares_mem (r s u : ℚ) :
    r ^ 2 + s ^ 2 + u ^ 2 ∈ excessValues 4 := by
  by_cases h : r ^ 2 + s ^ 2 = 0
  · have hv := mem_of_orthogonal ![1, 0, 0] ![0, u, 0] (by simp)
    rw [h]
    simpa [pow_two] using hv
  · have hv := mem_of_orthogonal ![-s, r, 0]
      ![-(u * r) / (r ^ 2 + s ^ 2), -(u * s) / (r ^ 2 + s ^ 2), 1]
      (by simp [dotProduct, Fin.sum_univ_three]; ring)
    convert hv using 1
    simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    field_simp
    ring

/-- **Two-sphere.** The values are exactly the squares of rational numbers. -/
theorem excessValues_three : excessValues 3 = {t | ∃ r : ℚ, t = r ^ 2} := by
  ext t
  constructor
  · rintro ⟨a, b, c, -, -, -, -, rfl⟩
    refine ⟨Matrix.det (Matrix.of ![a, b, c]) / triD a b c, ?_⟩
    have h : triGram a b c = Matrix.det (Matrix.of ![a, b, c] * (Matrix.of ![a, b, c])ᵀ) := by
      rw [triGram]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, det_mul, det_transpose, div_pow, pow_two (det _)]
  · rintro ⟨r, rfl⟩
    simpa [pow_two] using mem_of_orthogonal ![1, 0] ![0, r] (by simp)

/-- **Three-sphere and four-sphere.** The values are exactly the sums of three rational squares,
already on the three-sphere. -/
theorem excessValues_of_four_le_of_le_five {n : ℕ} (h4 : 4 ≤ n) (h5 : n ≤ 5) :
    excessValues n = {t | ∃ r s u : ℚ, t = r ^ 2 + s ^ 2 + u ^ 2} := by
  refine Set.Subset.antisymm ((excessValues_mono h5).trans ?_) ?_
  · rintro t ⟨a, b, c, ha, hb, hc, -, rfl⟩
    have hx : 0 ≤ 1 - (a ⬝ᵥ b) ^ 2 := by simpa [ha, hb] using dot_sq_le a b
    have hz : 0 ≤ 1 - (a ⬝ᵥ c) ^ 2 := by simpa [ha, hc] using dot_sq_le a c
    obtain ⟨i, j, k, h⟩ := (rationalFiveCoordinateUnitTriple _ _ (b ⬝ᵥ c) hx hz).mp
      ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩
    refine ⟨i / triD a b c, j / triD a b c, k / triD a b c, ?_⟩
    rw [triGram_unit ha hb hc, h]
    ring
  · rintro t ⟨r, s, u, rfl⟩
    exact excessValues_mono h4 (sum_three_squares_mem r s u)

/-- **Spheres of dimension at least five.** Every nonnegative rational number is a value, and no
other number is. -/
theorem excessValues_of_six_le {n : ℕ} (hn : 6 ≤ n) : excessValues n = {t | 0 ≤ t} := by
  ext t
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, -, rfl⟩
    change 0 ≤ triGram a b c / triD a b c ^ 2
    refine div_nonneg ?_ (sq_nonneg _)
    have h := dot_sq_le (b - (a ⬝ᵥ b) • a) (c - (a ⬝ᵥ c) • a)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ha, hb, hc, dotProduct_comm b a, dotProduct_comm c a] at h
    rw [triGram_unit ha hb hc]
    linarith
  · intro ht
    have ht' : 0 ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    obtain ⟨p, r, s, u, h⟩ := four_rational_squares (4 * t / (1 + t) ^ 2) (by positivity)
    refine excessValues_mono hn ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![(1 - t) / (1 + t), 0, p, r, s, u], ?_⟩
    have ha : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) ⬝ᵥ ![1, 0, 0, 0, 0, 0] = 1 := by simp
    have hb : (![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ) ⬝ᵥ ![0, 1, 0, 0, 0, 0] = 1 := by simp
    have hc : ![(1 - t) / (1 + t), 0, p, r, s, u] ⬝ᵥ ![(1 - t) / (1 + t), 0, p, r, s, u] = 1 := by
      have : ((1 - t) / (1 + t)) ^ 2 + 4 * t / (1 + t) ^ 2 = 1 := by field_simp; ring
      simp only [cons_dotProduct_cons, dotProduct_of_isEmpty]
      linear_combination this + h
    have hD : triD ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]
        ![(1 - t) / (1 + t), 0, p, r, s, u] = 2 / (1 + t) := by
      simp [triD]
      field_simp
      ring
    refine ⟨ha, hb, hc, ?_, ?_⟩
    · rw [hD]
      exact div_ne_zero two_ne_zero h1
    · rw [hD, triGram_unit ha hb hc]
      simp
      field_simp
      ring

end D5.S3.QuadraticForms.RationalTriangleExcess
