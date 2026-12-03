/- GID: D5/S3/Combinatorics/SubspaceCodes/ConjugateNormCriterion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/ConjugateNormCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace and norm characterize fixed conjugate Ore coefficients. -/

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.Ring

/-! # A conjugate coefficient in trace and norm coordinates

For an involutive automorphism of a characteristic-two field, the fixedness
of `a ^ 5 + ρ a ^ 2` is a scalar equation in the trace of `a` and the norm of
its trace-normalization. Under this equation the coefficient has an explicit
norm-coordinate formula.

This supplies a reduction for the binary-subfield slice of the quaternary
cyclic subspace-code search in §9(2) of
https://arxiv.org/html/2501.03802v1#S9, without asserting code existence.
-/

namespace D5.S3.Combinatorics.SubspaceCodes.ConjugateNormCriterion

/-- Fixedness of the conjugate Ore coefficient and its reconstruction from
the trace and normalized relative norm. The field need not be finite. -/
theorem conjugate_norm_criterion {K : Type*} [Field K] [CharP K 2]
    (ρ : K ≃+* K) (hρ : Function.Involutive ρ) (a : K) (ha : a ≠ ρ a) :
    let s := a + ρ a
    let r := a / s
    let w := r * ρ r
    let β := a ^ 5 + ρ a ^ 2
    (ρ β = β ↔ s ^ 3 * (w ^ 2 + w + 1) = 1) ∧
      (ρ β = β → β = s ^ 5 * (w ^ 3 + w + 1)) := by
  dsimp only
  let s := a + ρ a
  let r := a / s
  let w := r * ρ r
  let β := a ^ 5 + ρ a ^ 2
  change (ρ β = β ↔ s ^ 3 * (w ^ 2 + w + 1) = 1) ∧
    (ρ β = β → β = s ^ 5 * (w ^ 3 + w + 1))
  have hs : s ≠ 0 := fun h => ha (CharTwo.add_eq_zero.mp h)
  have hsf : ρ s = s := by
    dsimp [s]
    rw [map_add, hρ a, add_comm]
  have har : s * r = a := by
    dsimp [r]
    exact mul_div_cancel₀ a hs
  have hrr : r + ρ r = 1 := by
    dsimp [r]
    rw [map_div₀, hsf, ← add_div, div_self hs]
  have hrf : ρ r = r + 1 := by
    calc
      ρ r = r + (r + ρ r) := (CharTwo.add_cancel_left r (ρ r)).symm
      _ = r + 1 := by rw [hrr]
  have hwf : ρ w = w := by
    dsimp [w]
    rw [map_mul, hρ r, mul_comm]
  have hw : w = r ^ 2 + r := by
    dsimp [w]
    rw [hrf]
    ring
  have hr2 : r ^ 2 = r + w := by
    calc
      r ^ 2 = (r ^ 2 + r) + r := (CharTwo.add_cancel_right (r ^ 2) r).symm
      _ = r + w := by rw [hw]; ring
  have hr4 : r ^ 4 = r + w + w ^ 2 := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (r + w) ^ 2 := by rw [hr2]
      _ = r + w + w ^ 2 := by rw [CharTwo.add_sq, hr2]
  have hr5 : r ^ 5 = r * (w ^ 2 + w + 1) + w := by
    calc
      r ^ 5 = r * (r + w + w ^ 2) := by rw [← hr4]; ring
      _ = r ^ 2 + r * w + r * w ^ 2 := by ring
      _ = r * (w ^ 2 + w + 1) + w := by rw [hr2]; ring
  have hρa : ρ a = s * (r + 1) := by
    calc
      ρ a = ρ (s * r) := by rw [har]
      _ = s * (r + 1) := by rw [map_mul, hsf, hrf]
  have hβ : β = s ^ 5 * (r * (w ^ 2 + w + 1) + w) +
      s ^ 2 * (r + w + 1) := by
    calc
      β = (s * r) ^ 5 + (s * (r + 1)) ^ 2 := by rw [har, ← hρa]
      _ = _ := by
        rw [mul_pow, mul_pow, hr5, CharTwo.add_sq r 1, one_pow, hr2]
  have hsum : ρ β + β = s ^ 2 * (s ^ 3 * (w ^ 2 + w + 1) + 1) := by
    rw [hβ]
    simp only [map_add, map_mul, map_pow, map_one, hsf, hrf, hwf]
    calc
      _ = (s ^ 5 * (r * (w ^ 2 + w + 1) + w) + s ^ 2 * (r + w + 1)) +
          (s ^ 5 * (r * (w ^ 2 + w + 1) + w) + s ^ 2 * (r + w + 1)) +
          s ^ 2 * (s ^ 3 * (w ^ 2 + w + 1) + 1) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hiff : ρ β = β ↔ s ^ 3 * (w ^ 2 + w + 1) = 1 := by
    rw [← CharTwo.add_eq_zero, hsum, mul_eq_zero]
    simp only [pow_ne_zero 2 hs, false_or, CharTwo.add_eq_zero]
  refine ⟨hiff, fun hfixed => ?_⟩
  have hc : s ^ 5 * (w ^ 2 + w + 1) = s ^ 2 := by
    calc
      s ^ 5 * (w ^ 2 + w + 1) = s ^ 2 * (s ^ 3 * (w ^ 2 + w + 1)) := by ring
      _ = s ^ 2 := by rw [hiff.mp hfixed, mul_one]
  have hpoly : (w ^ 2 + w + 1) * (w + 1) = w ^ 3 + 1 := by
    calc
      _ = (w ^ 3 + 1) + ((w ^ 2 + w) + (w ^ 2 + w)) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  calc
    β = r * (s ^ 5 * (w ^ 2 + w + 1) + s ^ 2) +
        s ^ 5 * w + s ^ 2 * (w + 1) := by rw [hβ]; ring
    _ = s ^ 5 * w + s ^ 2 * (w + 1) := by
      rw [hc, CharTwo.add_self_eq_zero, mul_zero, zero_add]
    _ = s ^ 5 * w + (s ^ 5 * (w ^ 2 + w + 1)) * (w + 1) := by rw [hc]
    _ = s ^ 5 * (w ^ 3 + w + 1) := by rw [mul_assoc, hpoly]; ring

end D5.S3.Combinatorics.SubspaceCodes.ConjugateNormCriterion
