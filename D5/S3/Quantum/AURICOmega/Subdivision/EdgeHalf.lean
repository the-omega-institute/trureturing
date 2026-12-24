/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeHalf
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeHalf
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In every field, a slope t is a vertex of the edge subdivision with constant 1/2 exactly when t * j = 2^k - j for some naturals 0 < j < 2^k and, in characteristic two, t is 0 or 1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by
`t ↦ lam * t / (1 + lam * t)` and `t ↦ 1 + t / lam`. At the constant `lam = 2⁻¹` they are
classified in every field: a slope `t` is a vertex exactly when `t * j = 2 ^ k - j` for some
naturals `0 < j < 2 ^ k`, and, when `2 = 0` in the field, `t` is `0` or `1`. When `2 ≠ 0` the
second condition is automatic; in characteristic two the constant is `0`, the vertices are `1`
and `0`, and the existence statement holds for every slope.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf

open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

/-- Every vertex at the constant `2⁻¹` satisfies `t * j = 2 ^ k - j` for some naturals
`0 < j < 2 ^ k`, in every field. -/
private theorem exists_of_edgeVertex_half {F : Type*} [Field F] {t : F}
    (hv : EdgeVertex (2⁻¹ : F) t) :
    ∃ k j : ℕ, 0 < j ∧ j < 2 ^ k ∧ t * j = 2 ^ k - j := by
  induction hv with
  | root => exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  | @left s _ ih =>
    obtain ⟨k, j, hj0, hjk, h⟩ := ih
    by_cases h2 : (2 : F) = 0
    · -- characteristic two: the constant is `0` and the left map is constantly `0`
      refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
      have h0 : (2⁻¹ : F) = 0 := by rw [h2, inv_zero]
      have h4 : (2 : F) ^ 2 - 2 = 0 := by rw [h2]; simp
      rw [h0, zero_mul, zero_div, zero_mul]
      push_cast
      exact h4.symm
    -- `j` and `2 ^ k` cannot both vanish, so `j ≠ 0` in the field
    have hjF : (j : F) ≠ 0 := by
      intro hj; rw [hj, mul_zero] at h
      exact pow_ne_zero k h2 (by linear_combination -h)
    by_cases hsum : (2 : F) ^ k + j = 0
    · -- division by zero: the denominator `1 + 2⁻¹ * s` vanishes and the left map gives `0`,
      -- and `0 * (2 ^ k - j) = 2 ^ (k + 1) - (2 ^ k - j)`
      have hden : 1 + 2⁻¹ * s = 0 := by
        have e : (1 + 2⁻¹ * s) * (2 * j) = 2 ^ k + j := by field_simp; linear_combination h
        rw [hsum] at e
        exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero h2 hjF)
      refine ⟨k + 1, 2 ^ k - j, by omega, by rw [pow_succ]; omega, ?_⟩
      rw [hden, div_zero, zero_mul, Nat.cast_sub hjk.le, pow_succ]
      push_cast
      linear_combination -hsum
    · -- the generic case: `s = (2 ^ k - j) / j` and the left child is `(2 ^ k - j) / (2 ^ k + j)`
      have hs : s = (2 ^ k - j) / j := by field_simp; linear_combination h
      have hden : 1 + 2⁻¹ * s ≠ 0 := by
        rw [hs]
        have e : 1 + 2⁻¹ * ((2 ^ k - (j : F)) / j) = (2 ^ k + j) / (2 * j) := by
          field_simp; ring
        rw [e]; exact div_ne_zero hsum (mul_ne_zero h2 hjF)
      refine ⟨k + 1, 2 ^ k + j, by positivity, by rw [pow_succ]; omega, ?_⟩
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hden, hs]
      field_simp
      ring
  | @right s _ ih =>
    obtain ⟨k, j, hj0, hjk, h⟩ := ih
    refine ⟨k + 1, j, hj0, by rw [pow_succ]; omega, ?_⟩
    rw [div_inv_eq_mul, pow_succ]
    linear_combination 2 * h

/-- When `2 ≠ 0`, every slope with `t * j = 2 ^ k - j` for naturals `0 < j < 2 ^ k` is a vertex
at the constant `2⁻¹`. -/
private theorem edgeVertex_half_of_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {t : F}
    {k j : ℕ} (hj0 : 0 < j) (hjk : j < 2 ^ k) (h : t * j = 2 ^ k - j) :
    EdgeVertex (2⁻¹ : F) t := by
  induction k generalizing j t with
  | zero => omega
  | succ k ih =>
    have hjF : (j : F) ≠ 0 := by
      intro hj; rw [hj, mul_zero] at h
      exact pow_ne_zero (k + 1) h2 (by linear_combination -h)
    have hk : (2 : F) ^ k ≠ 0 := pow_ne_zero k h2
    rcases lt_trichotomy j (2 ^ k) with hlt | heq | hgt
    · -- `j < 2 ^ k`: `t = 1 + 2 * s` with `s = (2 ^ k - j) / j`, a right child
      have hs : EdgeVertex (2⁻¹ : F) ((2 ^ k - j) / j) := ih hj0 hlt (by field_simp)
      have ht : t = 1 + (2 ^ k - j) / j / 2⁻¹ := by
        rw [div_inv_eq_mul]; field_simp; rw [pow_succ] at h; linear_combination h
      rw [ht]; exact EdgeVertex.right hs
    · -- `j = 2 ^ k`: `t = 1`, the root
      subst heq
      push_cast at h; rw [pow_succ] at h
      have ht : t = 1 := mul_right_cancel₀ hk (by linear_combination h)
      rw [ht]; exact EdgeVertex.root
    · -- `j = 2 ^ k + i` with `0 < i < 2 ^ k`
      obtain ⟨i, rfl⟩ : ∃ i, j = 2 ^ k + i := ⟨j - 2 ^ k, by omega⟩
      have hi0 : 0 < i := by omega
      have hik : i < 2 ^ k := by rw [pow_succ] at hjk; omega
      push_cast at h hjF; rw [pow_succ] at h
      by_cases hiF : (i : F) = 0
      · -- `i` vanishes in the field: `t = 1`, the root
        rw [hiF] at h
        have ht : t = 1 := mul_right_cancel₀ hk (by linear_combination h)
        rw [ht]; exact EdgeVertex.root
      · -- otherwise `t` is the left child of `s = (2 ^ k - i) / i`
        have hs : EdgeVertex (2⁻¹ : F) ((2 ^ k - i) / i) := ih hi0 hik (by field_simp)
        have ht : t = 2⁻¹ * ((2 ^ k - i) / i) / (1 + 2⁻¹ * ((2 ^ k - i) / i)) := by
          have e : 1 + 2⁻¹ * ((2 ^ k - (i : F)) / i) = (2 ^ k + i) / (2 * i) := by
            field_simp; ring
          rw [e]
          field_simp
          linear_combination h
        rw [ht]; exact EdgeVertex.left hs

/-- In characteristic two the constant `2⁻¹` is `0`, and the only vertices are `0` and `1`. -/
private theorem eq_zero_or_one_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) {t : F}
    (hv : EdgeVertex (2⁻¹ : F) t) : t = 0 ∨ t = 1 := by
  have h0 : (2⁻¹ : F) = 0 := by rw [h2, inv_zero]
  induction hv with
  | root => exact Or.inr rfl
  | left _ _ => left; rw [h0, zero_mul, zero_div]
  | right _ _ => right; rw [h0, div_zero, add_zero]

/-- The vertices at the constant `1/2`, in every field: a slope `t` is a vertex exactly when
`t * j = 2 ^ k - j` for some naturals `0 < j < 2 ^ k` and, if `2 = 0`, `t` is `0` or `1`. -/
theorem edgeVertex_half_iff {F : Type*} [Field F] (t : F) :
    EdgeVertex (2⁻¹ : F) t ↔
      (∃ k j : ℕ, 0 < j ∧ j < 2 ^ k ∧ t * j = 2 ^ k - j) ∧ ((2 : F) ≠ 0 ∨ t = 0 ∨ t = 1) := by
  constructor
  · intro hv
    refine ⟨exists_of_edgeVertex_half hv, ?_⟩
    by_cases h2 : (2 : F) = 0
    · exact Or.inr (eq_zero_or_one_of_two_eq_zero h2 hv)
    · exact Or.inl h2
  · rintro ⟨⟨k, j, hj0, hjk, h⟩, h2 | rfl | rfl⟩
    · exact edgeVertex_half_of_exists h2 hj0 hjk h
    · by_cases h2 : (2 : F) = 0
      · -- characteristic two: `0` is the left child of the root
        have e : (2⁻¹ : F) * 1 / (1 + 2⁻¹ * 1) = 0 := by rw [h2, inv_zero, zero_mul, zero_div]
        have := EdgeVertex.left (EdgeVertex.root (lam := (2⁻¹ : F)))
        rwa [e] at this
      · exact edgeVertex_half_of_exists h2 hj0 hjk h
    · exact EdgeVertex.root

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
