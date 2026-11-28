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

A local Gram test gives a homogeneous quadratic and a signed determinant bound
for normalized, bi-invariant group kernels.
-/

compile_only_with_mathlib

namespace D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder

variable {G R : Type*} [Group G] [CommRing R] [StarRing R] [TrivialStar R]

/-- The four test words, indexed by position so repetitions are allowed. -/
def fourWordPoints (g h : G) : Fin 4 → G :=
  ![g, g * g, h⁻¹ * (g * h), h⁻¹ * (g * h) * g]

private theorem fourWord_form {M : Matrix (Fin 4) (Fin 4) R} (hs : M.IsHermitian)
    (x y : R) :
    dotProduct ![x, -y, y, -x] (M.mulVec ![x, -y, y, -x]) =
      (M 0 0 + M 3 3 - 2 * M 0 3) * x ^ 2 +
        2 * (M 0 2 + M 1 3 - M 0 1 - M 2 3) * x * y +
        (M 1 1 + M 2 2 - 2 * M 1 2) * y ^ 2 := by
  have symm (i j : Fin 4) : M j i = M i j := by simpa using hs.apply i j
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, symm 0 1, symm 0 2, symm 0 3,
    symm 1 2, symm 1 3, symm 2 3]
  ring

/-- The test vector `(x, -y, y, -x)` requires PSD only on the four indexed words.
Translation invariance identifies the entries in its three coefficients. -/
theorem groupKernel_four_word_homogeneous [PartialOrder R] {K : Matrix G G R}
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G)
    (hPSD : (K.submatrix (fourWordPoints g h) (fourWordPoints g h)).PosSemidef)
    (x y : R) :
    0 ≤ 2 * ((1 - K 1 g) * x ^ 2 - 2 * (K 1 g - K (g * h) (h * g)) * x * y +
      (1 - K (h⁻¹ * (g * h)) (g * g)) * y ^ 2) := by
  let q := h⁻¹ * (g * h)
  have hdiag (z : G) : K z z = 1 := by simpa [hunit] using hl z 1 1
  have symm (i j : Fin 4) : K (fourWordPoints g h j) (fourWordPoints g h i) =
      K (fourWordPoints g h i) (fourWordPoints g h j) := by
    simpa [Matrix.submatrix] using hPSD.isHermitian.apply i j
  have hgq : K g q = K (g * h) (h * g) := by
    calc
      K g q = K q g := (symm 0 2).symm
      _ = _ := by simpa [q] using (hl h q g).symm
  have hgqg : K g (q * g) = K 1 g := by
    calc
      _ = K 1 q := by simpa using hr g 1 q
      _ = K h (g * h) := by simpa [q] using (hl h 1 q).symm
      _ = _ := by simpa using hr h 1 g
  have hgg : K g (g * g) = K 1 g := by simpa using hl g 1 g
  have hqqg : K q (q * g) = K 1 g := by simpa using hl q 1 g
  have hggqg : K (g * g) (q * g) = K (g * h) (h * g) := (hr g g q).trans hgq
  have hggq : K (g * g) q = K q (g * g) := (symm 1 2).symm
  have hQ := hPSD.dotProduct_mulVec_nonneg ![x, -y, y, -x]
  rw [star_trivial, fourWord_form hPSD.isHermitian] at hQ
  dsimp only [q] at hgq hgqg hqqg hggqg hggq
  simp [Matrix.submatrix, fourWordPoints, hdiag, hgq, hgqg, hgg, hqqg, hggqg, hggq] at hQ
  ring_nf at hQ ⊢
  exact hQ

/-- The diagonal and determinant inequalities of the antisymmetric four-word form.
The kernel entries may have either sign. -/
theorem groupKernel_order_overlap_bound [LinearOrder R] [IsStrictOrderedRing R]
    {K : Matrix G G R}
    (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G)
    (hPSD : (K.submatrix (fourWordPoints g h) (fourWordPoints g h)).PosSemidef) :
    K 1 g ≤ 1 ∧ K (h⁻¹ * (g * h)) (g * g) ≤ 1 ∧
      (K 1 g - K (g * h) (h * g)) ^ 2 ≤ (1 - K 1 g) * (1 - K (h⁻¹ * (g * h)) (g * g)) := by
  let A := 1 - K 1 g
  let B := K 1 g - K (g * h) (h * g)
  let C := 1 - K (h⁻¹ * (g * h)) (g * g)
  have hQ (x y : R) : 0 ≤ A * x ^ 2 - 2 * B * x * y + C * y ^ 2 := by
    have h := groupKernel_four_word_homogeneous hunit hl hr g h hPSD x y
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
