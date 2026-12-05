/- GID: D5/S3/Arith/Congruence/RationalTangentFourMoments/Attainment
   generality: G
   mirror-B: D5/B/S3/Arith/Congruence/RationalTangentFourMoments/Attainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every positive multiple of 2304 admits a conjugation-symmetric radius-five panel with vanishing first four harmonics. -/

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Four vanishing harmonics on a conjugation-symmetric rational circle panel

Integer coordinates on the radius-five circle represent rational unit phases. The
power coordinates below are their harmonic numerators before division by a power of five.
-/

namespace D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment

open scoped BigOperators

/-- Real and imaginary numerators of the indicated power of an integer pair. -/
def powerNumerators (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := powerNumerators x y n
    (x * p.1 - y * p.2, y * p.1 + x * p.2)

/-- Every positive multiple of 2304 is the size of a conjugation-invariant
rational phase panel on ten signed sites with all first four harmonics zero.
The radius is five, so vanishing numerator sums certify the rational moments. -/
theorem four_harmonics_attained (m : ℕ) (hm : 0 < m) :
    ∃ (x y : Fin 10 → ℤ) (w : Fin 10 → ℕ) (c : Fin 10 → Fin 10),
      (∀ i, (x i)^2 + (y i)^2 = 5^2) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i) = m * 2304 ∧
      (∀ i, c (c i) = i ∧ x (c i) = x i ∧ y (c i) = -y i ∧ w (c i) = w i) ∧
      ∀ k : Fin 4,
        (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).1) = 0 ∧
        (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).2) = 0 := by
  let x : Fin 10 → ℤ := ![5,-5,0,0,3,3,-3,-3,-4,-4]
  let y : Fin 10 → ℤ := ![0,0,5,-5,4,-4,4,-4,3,-3]
  let w : Fin 10 → ℕ := ![358,288,204,204,300,300,225,225,100,100]
  let c : Fin 10 → Fin 10 := ![0,1,3,2,5,4,7,6,9,8]
  have circ : ∀ i, (x i)^2 + (y i)^2 = 5^2 := by decide
  have pos : ∀ i, 0 < w i := by decide
  have mass : (∑ i, w i) = 2304 := by decide
  have conjugate : ∀ i, c (c i) = i ∧ x (c i) = x i ∧
      y (c i) = -y i ∧ w (c i) = w i := by decide
  have moments : ∀ k : Fin 4,
      (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).1) = 0 ∧
      (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).2) = 0 := by decide
  refine ⟨x, y, fun i => m * w i, c, circ, fun i => Nat.mul_pos hm (pos i), ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, mass]
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := conjugate i
    exact ⟨h₁, h₂, h₃, congrArg (m * ·) h₄⟩
  · intro k
    simp only [Nat.cast_mul, mul_assoc, ← Finset.mul_sum, (moments k).1,
      (moments k).2, mul_zero, and_self]

end D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment
