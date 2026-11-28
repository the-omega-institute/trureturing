/- GID: D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-word quadratic inequality for bi-invariant positive semidefinite group kernels. -/

import OmegaBuild.Commands
import Mathlib.Algebra.Group.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-word order overlap

A four-word quadratic test for normalized, bi-invariant positive semidefinite
group kernels. The test also gives a polynomial lower bound on the reversed-order
overlap when one mixed entry of the kernel is nonnegative.
-/

compile_only_with_mathlib

namespace D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder

variable {G R : Type*} [Group G] [CommRing R] [StarRing R] [TrivialStar R]

/-- The test vector `(1, -a, a, -1)` on `g, g*g, q, q*g`, where `q = h⁻¹*(g*h)`.
The weight is arbitrary and the kernel may have signed entries. -/
theorem groupKernel_four_word_quadratic [PartialOrder R] {K : Matrix G G R} (hPSD : K.PosSemidef)
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G) (a : R) :
    0 ≤ 2 + 2 * a ^ 2 - 4 * a * K 1 g - 2 * K 1 g +
      4 * a * K (g * h) (h * g) - 2 * a ^ 2 * K (h⁻¹ * (g * h)) (g * g) := by
  let q := h⁻¹ * (g * h)
  change 0 ≤ _ + 4 * a * K (g * h) (h * g) - 2 * a ^ 2 * K q (g * g)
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
  have hQ := (hPSD.submatrix points).dotProduct_mulVec_nonneg ![1, -a, a, -1]
  simp [Matrix.submatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, points, hdiag,
    hs g (g * g), hs g q, hs g (q * g), hs q (g * g), hs (g * g) (q * g),
    hs q (q * g), h12, h13, h14, h24, h34] at hQ
  ring_nf at hQ ⊢
  exact hQ

/-- The overlap bound only needs a sign assumption at the mixed word. -/
theorem groupKernel_order_overlap_bound [LinearOrder R] [IsStrictOrderedRing R]
    {K : Matrix G G R} (hPSD : K.PosSemidef)
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G)
    (hn : 0 ≤ K (h⁻¹ * (g * h)) (g * g)) :
    K 1 g ^ 2 + K 1 g - 1 ≤ 2 * K 1 g * K (g * h) (h * g) := by
  have hq := groupKernel_four_word_quadratic hPSD hunit hl hr g h (K 1 g)
  have hm := mul_nonneg (sq_nonneg (K 1 g)) hn
  nlinarith only [hq, hm]

end D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
