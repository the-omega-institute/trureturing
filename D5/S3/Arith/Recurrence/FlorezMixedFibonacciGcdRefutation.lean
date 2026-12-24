/- GID: D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Content, mathlib/module/Mathlib.Tactic.Ring]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.claim; result=D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.result; claim=D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation.claim
   digest: Non-equivalent Lucas and Fibonacci type polynomials can have a degree-two gcd. -/

import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Arith.Recurrence.FlorezMixedFibonacciGcdRefutation

open Polynomial

private noncomputable def term (p₀ p₁ d g : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => p₀
  | 1 => p₁
  | n + 2 => d * term p₀ p₁ d g (n + 1) + g * term p₀ p₁ d g n

/-- The proposed answer to Flórez–Higuita–Mukherjee §6.1(1), up to polynomial units.
The condition `p₀ ∣ 2` encodes their integral Lucas scaling `α = 2 / p₀`. -/
def claim : Prop :=
  ∀ (p₀ : ℤ) (p₁ dL gL dF gF : Polynomial ℤ) (k m : ℕ),
    p₀ ≠ 0 → p₀ ∣ 2 → p₁ ≠ 0 → dL ≠ 0 → gL ≠ 0 → dF ≠ 0 → gF ≠ 0 →
    2 * p₁ = C p₀ * dL →
    gcd (C p₀) p₁ = 1 → gcd (C p₀) dL = 1 → gcd (C p₀) gL = 1 →
    gcd dL gL = 1 → gcd dF gF = 1 →
    (dL, gL) ≠ (dF, gF) → 0 < k → 0 < m →
    Associated (gcd (term (C p₀) p₁ dL gL k) (term 0 1 dF gF m)) 1 ∨
    Associated (gcd (term (C p₀) p₁ dL gL k) (term 0 1 dF gF m)) X

private theorem gcd_X_two : gcd (X : Polynomial ℤ) 2 = 1 := by
  apply irreducible_X.gcd_eq_one_iff.mpr
  rw [X_dvd_iff]
  norm_num

/-- The Lucas term at index two and the Fibonacci term at index three both equal
`X^2 + 2`, with distinct recurrence pairs `(X, 1)` and `(X, 2)`. -/
theorem result : ¬ claim := by
  intro h
  have hTwoX : gcd (2 : Polynomial ℤ) X = 1 :=
    (gcd_comm _ _).trans gcd_X_two
  have hPair : ((X : Polynomial ℤ), (1 : Polynomial ℤ)) ≠ (X, 2) := by
    intro he
    have he' := congrArg (fun p : Polynomial ℤ × Polynomial ℤ => p.2.coeff 0) he
    norm_num at he'
  have hLucas : term (C (2 : ℤ)) X X 1 2 = (X : Polynomial ℤ) ^ 2 + 2 := by
    change X * X + 1 * C (2 : ℤ) = X ^ 2 + 2
    rw [map_ofNat]
    ring
  have hFibonacci : term 0 1 X 2 3 = (X : Polynomial ℤ) ^ 2 + 2 := by
    change X * (X * 1 + 2 * 0) + 2 * 1 = X ^ 2 + 2
    ring
  have hGcd := h 2 X X 1 X 2 2 3 (by norm_num) dvd_rfl X_ne_zero X_ne_zero
    one_ne_zero X_ne_zero (by norm_num) (by rw [map_ofNat])
    (by simpa only [map_ofNat] using hTwoX) (by simpa only [map_ofNat] using hTwoX)
    (by simp) (by simp) gcd_X_two hPair (by decide) (by decide)
  rw [hLucas, hFibonacci] at hGcd
  have hDegree : ((X : Polynomial ℤ) ^ 2 + 2).natDegree = 2 := by
    simpa only [map_ofNat] using (natDegree_X_pow_add_C (n := 2) (r := (2 : ℤ)))
  have hSelf : (X : Polynomial ℤ) ^ 2 + 2 ∣ gcd (X ^ 2 + 2) (X ^ 2 + 2) :=
    dvd_gcd dvd_rfl dvd_rfl
  rcases hGcd with hOne | hX
  · have hLe := natDegree_le_of_dvd (hSelf.trans hOne.dvd) one_ne_zero
    norm_num [hDegree] at hLe
  · have hLe := natDegree_le_of_dvd (hSelf.trans hX.dvd) X_ne_zero
    norm_num [hDegree] at hLe

end D5.S3.Arith.Recurrence.FlorezMixedFibonacciGcdRefutation
