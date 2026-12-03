/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/Coordinates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinates and matrix multiplication in the integral upper unitriangular group. -/

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace IntegralU5

/-- The ten strict-upper entries, in column order. -/
@[ext]
structure U5 where
  a12 : ℤ
  a13 : ℤ
  a23 : ℤ
  a14 : ℤ
  a24 : ℤ
  a34 : ℤ
  a15 : ℤ
  a25 : ℤ
  a35 : ℤ
  a45 : ℤ

namespace U5

instance : One U5 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

def product (x y : U5) : U5 :=
  ⟨x.a12 + y.a12,
   x.a13 + y.a13 + x.a12 * y.a23,
   x.a23 + y.a23,
   x.a14 + y.a14 + x.a12 * y.a24 + x.a13 * y.a34,
   x.a24 + y.a24 + x.a23 * y.a34,
   x.a34 + y.a34,
   x.a15 + y.a15 + x.a12 * y.a25 + x.a13 * y.a35 + x.a14 * y.a45,
   x.a25 + y.a25 + x.a23 * y.a35 + x.a24 * y.a45,
   x.a35 + y.a35 + x.a34 * y.a45,
   x.a45 + y.a45⟩

instance : Mul U5 := ⟨product⟩

theorem mul_def (x y : U5) : x * y = product x y := rfl

/-- Solve for a left inverse, in increasing order of distance from the diagonal. -/
def inverse (x : U5) : U5 :=
  let b12 := -x.a12
  let b23 := -x.a23
  let b34 := -x.a34
  let b45 := -x.a45
  let b13 := -x.a13 - b12 * x.a23
  let b24 := -x.a24 - b23 * x.a34
  let b35 := -x.a35 - b34 * x.a45
  let b14 := -x.a14 - b12 * x.a24 - b13 * x.a34
  let b25 := -x.a25 - b23 * x.a35 - b24 * x.a45
  let b15 := -x.a15 - b12 * x.a25 - b13 * x.a35 - b14 * x.a45
  ⟨b12, b13, b23, b14, b24, b34, b15, b25, b35, b45⟩

instance : Inv U5 := ⟨inverse⟩

theorem inv_def (x : U5) : x⁻¹ = inverse x := rfl

theorem one_def : (1 : U5) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

set_option backward.isDefEq.respectTransparency false in
instance : Group U5 where
  mul_assoc x y z := by ext <;> simp only [mul_def, product] <;> ring
  one_mul x := by ext <;> simp only [mul_def, product, one_def] <;> ring
  mul_one x := by ext <;> simp only [mul_def, product, one_def] <;> ring
  inv_mul_cancel x := by
    ext <;> simp only [mul_def, product, one_def, inv_def, inverse] <;> ring

/-- Insert the diagonal ones and the lower-triangular zeros. -/
def matrix (x : U5) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, x.a12, x.a13, x.a14, x.a15;
     0, 1,     x.a23, x.a24, x.a25;
     0, 0,     1,     x.a34, x.a35;
     0, 0,     0,     1,     x.a45;
     0, 0,     0,     0,     1]

private theorem matrix_mul (x y : U5) : matrix (x * y) = matrix x * matrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_succ, mul_def, product] <;> ring

private theorem matrix_injective : Function.Injective matrix := by
  intro x y h
  ext
  all_goals
    first
    | exact congrFun (congrFun h 0) 1
    | exact congrFun (congrFun h 0) 2
    | exact congrFun (congrFun h 1) 2
    | exact congrFun (congrFun h 0) 3
    | exact congrFun (congrFun h 1) 3
    | exact congrFun (congrFun h 2) 3
    | exact congrFun (congrFun h 0) 4
    | exact congrFun (congrFun h 1) 4
    | exact congrFun (congrFun h 2) 4
    | exact congrFun (congrFun h 3) 4

/-- The submonoid of matrices with diagonal ones and zeros strictly below it. -/
def unitriangular : Submonoid (Matrix (Fin 5) (Fin 5) ℤ) where
  carrier := {m | ∀ i j, j ≤ i → m i j = if i = j then 1 else 0}
  one_mem' := by
    intro i j _
    exact Matrix.one_apply
  mul_mem' := by
    intro a b ha hb i j hij
    rw [Matrix.mul_apply]
    rcases lt_or_eq_of_le hij with h | h
    · rw [ite_eq_right (ne_of_gt h)]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · rw [ha i k hki.le, ite_eq_right (ne_of_gt hki), zero_mul]
      · have hik := le_of_not_gt hki
        have hjk := h.trans_le hik
        rw [hb k j hjk.le, ite_eq_right (ne_of_gt hjk), mul_zero]
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · rw [ha i i le_rfl, hb i i le_rfl, ite_eq_left rfl, one_mul]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with h | h
        · rw [ha i k h.le, ite_eq_right (ne_of_gt h), zero_mul]
        · rw [hb k i h.le, ite_eq_right (ne_of_gt h), mul_zero]
      · simp

private theorem matrix_mem (x : U5) : matrix x ∈ unitriangular := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [matrix, Fin.ext_iff]

private def ofMatrix (m : unitriangular) : U5 :=
  ⟨m.val 0 1, m.val 0 2, m.val 1 2, m.val 0 3, m.val 1 3,
    m.val 2 3, m.val 0 4, m.val 1 4, m.val 2 4, m.val 3 4⟩

private theorem matrix_ofMatrix (m : unitriangular) : matrix (ofMatrix m) = m.val := by
  ext i j
  have hm : ∀ i j, j ≤ i → m.val i j = if i = j then 1 else 0 := m.property
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | symm; exact hm 0 0 (by decide)
    | symm; exact hm 1 0 (by decide)
    | symm; exact hm 1 1 (by decide)
    | symm; exact hm 2 0 (by decide)
    | symm; exact hm 2 1 (by decide)
    | symm; exact hm 2 2 (by decide)
    | symm; exact hm 3 0 (by decide)
    | symm; exact hm 3 1 (by decide)
    | symm; exact hm 3 2 (by decide)
    | symm; exact hm 3 3 (by decide)
    | symm; exact hm 4 0 (by decide)
    | symm; exact hm 4 1 (by decide)
    | symm; exact hm 4 2 (by decide)
    | symm; exact hm 4 3 (by decide)
    | symm; exact hm 4 4 (by decide)

/-- The coordinate group with its literal integral unitriangular matrix realization. -/
def matrixEquiv : U5 ≃* unitriangular where
  toFun x := ⟨matrix x, matrix_mem x⟩
  invFun := ofMatrix
  left_inv x := matrix_injective (matrix_ofMatrix ⟨matrix x, matrix_mem x⟩)
  right_inv m := Subtype.ext (matrix_ofMatrix m)
  map_mul' x y := Subtype.ext (matrix_mul x y)

end U5
end IntegralU5
