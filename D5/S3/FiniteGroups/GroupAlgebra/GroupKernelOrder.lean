/- GID: D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-word determinant bound for bi-invariant positive semidefinite group kernels. -/

import OmegaBuild.Commands
import Mathlib.Algebra.Group.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-word order overlap

A four-word quadratic test and a signed determinant bound for normalized,
bi-invariant positive semidefinite group kernels.
-/

compile_only_with_mathlib

namespace D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder

variable {G R : Type*} [Group G] [CommRing R] [StarRing R] [TrivialStar R]

private theorem four_word_homogeneous [PartialOrder R] {K : Matrix G G R} (hPSD : K.PosSemidef)
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G) (x y : R) :
    0 ≤ 2 * ((1 - K 1 g) * x ^ 2 - 2 * (K 1 g - K (g * h) (h * g)) * x * y +
      (1 - K (h⁻¹ * (g * h)) (g * g)) * y ^ 2) := by
  let q := h⁻¹ * (g * h)
  change 0 ≤ 2 * (_ + (1 - K q (g * g)) * y ^ 2)
  have hdiag (x : G) : K x x = 1 := by simpa [hunit] using hl x 1 1
  have hs (x y : G) : K y x = K x y := by simpa using hPSD.isHermitian.apply x y
  have h12 : K g (g * g) = K 1 g := by simpa using hl g 1 g
  have h34 : K q (q * g) = K 1 g := by simpa using hl q 1 g
  have h13 : K g q = K (g * h) (h * g) := by
    calc
      K g q = K q g := hs q g
      _ = _ := by simpa [q] using (hl h q g).symm
  have h14 : K g (q * g) = K 1 g := by
    calc
      _ = K 1 q := by simpa using hr g 1 q
      _ = K h (g * h) := by simpa [q] using (hl h 1 q).symm
      _ = _ := by simpa using hr h 1 g
  have h24 : K (g * g) (q * g) = K (g * h) (h * g) := (hr g g q).trans h13
  let points : Fin 4 → G := ![g, g * g, q, q * g]
  have hQ := (hPSD.submatrix points).dotProduct_mulVec_nonneg ![x, -y, y, -x]
  simp [Matrix.submatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, points, hdiag,
    hs g (g * g), hs g q, hs g (q * g), hs q (g * g), hs (g * g) (q * g),
    hs q (q * g), h12, h13, h14, h24, h34] at hQ
  ring_nf at hQ ⊢
  exact hQ

/-- The test vector `(1, -a, a, -1)` on `g, g*g, q, q*g`, where `q = h⁻¹*(g*h)`.
The weight is arbitrary and the kernel may have signed entries. -/
theorem groupKernel_four_word_quadratic [PartialOrder R] {K : Matrix G G R} (hPSD : K.PosSemidef)
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G) (a : R) :
    0 ≤ 2 + 2 * a ^ 2 - 4 * a * K 1 g - 2 * K 1 g +
      4 * a * K (g * h) (h * g) - 2 * a ^ 2 * K (h⁻¹ * (g * h)) (g * g) := by
  have hQ := four_word_homogeneous hPSD hunit hl hr g h 1 a
  ring_nf at hQ ⊢
  exact hQ

/-- The diagonal and determinant inequalities of the antisymmetric four-word form.
The kernel entries may have either sign. -/
theorem groupKernel_order_overlap_bound [LinearOrder R] [IsStrictOrderedRing R]
    {K : Matrix G G R} (hPSD : K.PosSemidef)
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G) :
    K 1 g ≤ 1 ∧ K (h⁻¹ * (g * h)) (g * g) ≤ 1 ∧
      (K 1 g - K (g * h) (h * g)) ^ 2 ≤ (1 - K 1 g) * (1 - K (h⁻¹ * (g * h)) (g * g)) := by
  let A := 1 - K 1 g
  let B := K 1 g - K (g * h) (h * g)
  let C := 1 - K (h⁻¹ * (g * h)) (g * g)
  have hQ (x y : R) : 0 ≤ A * x ^ 2 - 2 * B * x * y + C * y ^ 2 := by
    have h := four_word_homogeneous hPSD hunit hl hr g h x y
    change 0 ≤ 2 * (A * x ^ 2 - 2 * B * x * y + C * y ^ 2) at h
    exact nonneg_of_mul_nonneg_right h zero_lt_two
  have hA : 0 ≤ A := by simpa using hQ 1 0
  have hC : 0 ≤ C := by simpa using hQ 0 1
  refine ⟨sub_nonneg.mp hA, sub_nonneg.mp hC, ?_⟩
  change B ^ 2 ≤ A * C
  rcases hC.eq_or_lt with hzero | hpos
  · have h := hQ (2 * B) (A + 1)
    rw [← hzero, zero_mul, add_zero] at h
    rw [← hzero, mul_zero]
    nlinarith only [h]
  · have h : 0 ≤ C * (A * C - B ^ 2) := by
      convert hQ C B using 1
      ring
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp h)

end D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
