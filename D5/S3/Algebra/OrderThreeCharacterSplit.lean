/- GID: D5/S3/Algebra/OrderThreeCharacterSplit
   generality: G
   mirror-B: D5/B/S3/Algebra/OrderThreeCharacterSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Prod]
   utility: none
   digest: Separate a diagonal character of two commuting cubic actions. -/

import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The nontrivial diagonal character of two commuting order-three
operators separates into three joint characters in characteristic two.
In the double-three rotation of the nine-cube, the third sector gives
the five-cube quotient of the trace-zero closed-neighborhood code. -/

set_option autoImplicit false

namespace D5.S3.Algebra.OrderThreeCharacterSplit

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Character projection for a cubic operator in characteristic two. -/
def characterPart (s : M →ₗ[K] M) (r : K) (x : M) : M :=
  x + (r ^ 2) • s x + r • s (s x)

private theorem cube_of_quadratic {w : K} (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  have he := congrArg (fun a : K => (w - 1) * a) h
  have hr : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
  rw [hr, mul_zero] at he
  exact sub_eq_zero.mp he

private theorem characterPart_eigen (s : M →ₗ[K] M)
    (hs : ∀ x, s (s (s x)) = x) (r : K) (hr : r ^ 3 = 1) (x : M) :
    s (characterPart s r x) = r • characterPart s r x := by
  have hmul : r * r ^ 2 = 1 := by
    calc
      r * r ^ 2 = r ^ 3 := by ring
      _ = 1 := hr
  simp only [characterPart, map_add, map_smul, hs, smul_add, smul_smul, hmul,
    one_smul, ← pow_two]
  abel

variable [CharP K 2]

/-- The diagonal eigenspace for `w` splits into the joint characters
`(1,w)`, `(w,1)` and `(w²,w²)` under the two commuting actions.
The summands are given by explicit linear combinations of the first action. -/
theorem split_diagonal_character (s t : M →ₗ[K] M) (w : K)
    (hw : w ^ 2 + w + 1 = 0)
    (hs : ∀ x, s (s (s x)) = x) (hst : ∀ x, s (t x) = t (s x))
    (x : M) (hx : s (t x) = w • x) :
    let a := characterPart s 1 x
    let b := characterPart s w x
    let c := characterPart s (w ^ 2) x
    x = a + b + c ∧
      (s a = a ∧ t a = w • a) ∧
      (s b = w • b ∧ t b = b) ∧
      (s c = (w ^ 2) • c ∧ t c = (w ^ 2) • c) := by
  dsimp only
  have hw3 := cube_of_quadratic hw
  have hw4 : (w ^ 2) ^ 2 = w := by
    calc
      (w ^ 2) ^ 2 = w ^ 3 * w := by ring
      _ = w := by rw [hw3, one_mul]
  have hw6 : (w ^ 2) ^ 3 = 1 := by
    calc
      (w ^ 2) ^ 3 = (w ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hw3, one_pow]
  have hsum₁ : (1 : K) + w ^ 2 + w = 0 := by
    calc
      _ = w ^ 2 + w + 1 := by ring
      _ = 0 := hw
  have hsum₂ : (1 : K) + w + w ^ 2 = 0 := by
    calc
      _ = w ^ 2 + w + 1 := by ring
      _ = 0 := hw
  have hdouble : x + x = 0 := by
    rw [← two_smul K x, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_smul]
  have hsecond (r : K) (hr : r ^ 3 = 1) :
      t (characterPart s r x) = (w * r ^ 2) • characterPart s r x := by
    have hi : Function.Injective s := by
      intro y z h
      simpa only [hs] using congrArg (fun u => s (s u)) h
    apply hi
    have hc : t (characterPart s r x) = characterPart s r (t x) := by
      simp only [characterPart, map_add, map_smul, ← hst]
    have hm : w * r ^ 2 * r = w := by
      calc
        _ = w * r ^ 3 := by ring
        _ = w := by rw [hr, mul_one]
    calc
      s (t (characterPart s r x)) = s (characterPart s r (t x)) := congrArg s hc
      _ = characterPart s r (s (t x)) := by
        simp only [characterPart, map_add, map_smul]
      _ = w • characterPart s r x := by
        rw [hx]
        simp only [characterPart, map_smul, smul_add, smul_smul]
        rw [mul_comm r w, mul_comm (r ^ 2) w]
      _ = s ((w * r ^ 2) • characterPart s r x) := by
        rw [map_smul, characterPart_eigen s hs r hr, smul_smul, hm]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [characterPart, one_pow, one_smul, hw4]
    have he :
        (x + s x + s (s x)) + (x + (w ^ 2) • s x + w • s (s x)) +
          (x + w • s x + (w ^ 2) • s (s x)) =
        x + x + x + ((1 : K) + w ^ 2 + w) • s x +
          ((1 : K) + w + w ^ 2) • s (s x) := by
      simp only [add_smul, one_smul]
      abel
    rw [he, hdouble, zero_add, hsum₁, hsum₂, zero_smul, add_zero, zero_smul, add_zero]
  · simpa only [one_smul] using characterPart_eigen s hs (1 : K) (by simp) x
  · simpa only [one_pow, mul_one] using hsecond 1 (by simp)
  · exact characterPart_eigen s hs w hw3 x
  · have hm : w * w ^ 2 = 1 := by
      calc
        _ = w ^ 3 := by ring
        _ = 1 := hw3
    simpa only [hm, one_smul] using hsecond w hw3
  · exact characterPart_eigen s hs (w ^ 2) hw6 x
  · simpa only [hw4, ← pow_two] using hsecond (w ^ 2) hw6

end D5.S3.Algebra.OrderThreeCharacterSplit
