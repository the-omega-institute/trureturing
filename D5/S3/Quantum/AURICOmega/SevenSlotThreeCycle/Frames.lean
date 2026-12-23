/- GID: D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/Frames
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted two-triangle construction gives seven-slot projections over fields of characteristic zero. -/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

open Matrix

namespace D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle

variable {K : Type*} [Field K] [CharZero K]

def orbit (i : Fin 7) : Fin 7 := (![1, 2, 0, 4, 5, 3, 6] : Fin 7 → Fin 7) i

def FixedProjection (P : Matrix (Fin 7) (Fin 7) K) : Prop :=
  P.transpose = P ∧ P * P = P ∧
    (∀ i, P i i = 3 / 7) ∧ (∀ i j, P (orbit i) (orbit j) = P i j)

private theorem orbit_order (i : Fin 7) : orbit (orbit (orbit i)) = i := by
  fin_cases i <;> decide

/-- The coordinate permutation with two three-cycles and a fixed final slot. -/
def cycle : Equiv.Perm (Fin 7) where
  toFun := orbit
  invFun i := orbit (orbit i)
  left_inv := orbit_order
  right_inv := orbit_order

/-- The book's fixed locus, expressed as commutation with the permutation matrix. -/
def CommutingProjection (P : Matrix (Fin 7) (Fin 7) K) : Prop :=
  P.transpose = P ∧ P * P = P ∧
    (∀ i, P i i = 3 / 7) ∧ Commute (cycle.permMatrix K) P

theorem fixedProjection_iff_commuting (P : Matrix (Fin 7) (Fin 7) K) :
    FixedProjection P ↔ CommutingProjection P := by
  suffices (∀ i j, P (orbit i) (orbit j) = P i j) ↔ Commute (cycle.permMatrix K) P by
    simp only [FixedProjection, CommutingProjection, this]
  constructor
  · intro h
    change cycle.toPEquiv.toMatrix * P = P * cycle.toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    apply Matrix.ext
    intro i j
    have hi : P (cycle i) (cycle (cycle.symm j)) = P i (cycle.symm j) := h i (cycle.symm j)
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] using hi
  · intro h i j
    have h' : cycle.toPEquiv.toMatrix * P = P * cycle.toPEquiv.toMatrix := h.eq
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h'
    have e := congrArg (fun M : Matrix (Fin 7) (Fin 7) K => M i (cycle j)) h'
    change P (cycle i) (cycle j) = P i j
    simpa only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] using e

private def frame (a b x y : K) : Matrix (Fin 7) (Fin 3) K :=
  !![a, 1, 0;
     a, -1 / 2, 1 / 2;
     a, -1 / 2, -1 / 2;
     b, x, y;
     b, (-x - 3 * y) / 2, (x - y) / 2;
     b, (-x + 3 * y) / 2, (-x - y) / 2;
     1, 0, 0]

private def weights (a : K) : Fin 3 → K :=
  ![1, 1 - a ^ 2, 3 * (1 - a ^ 2)]

private theorem weighted_frame_operator {a b x y : K}
    (heights : a ^ 2 + b ^ 2 = 4 / 9)
    (norm : (1 - a ^ 2) * (x ^ 2 + 3 * y ^ 2) = 1 - b ^ 2) :
    ((3 / 7 : K) • diagonal (weights a) * (frame a b x y).transpose) *
      frame a b x y = 1 := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  ext i j
  rw [Matrix.smul_apply, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [frame, weights, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  all_goals
    solve
    | linear_combination (9 / 7 : K) * heights
    | linear_combination (-9 / 14 : K) * heights + (9 / 14 : K) * norm
    | apply Or.inr
      ring
    | ring

private def turn : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0;
     0, -1 / 2, 1 / 2;
     0, -3 / 2, -1 / 2]

private theorem orbit_frame (a b x y : K) :
    (frame a b x y).submatrix orbit id = frame a b x y * turn := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, frame, orbit, turn, Fin.sum_univ_succ] <;> ring

private theorem turn_preserves_weights (a : K) :
    turn * diagonal (weights a) * (turn : Matrix (Fin 3) (Fin 3) K).transpose =
      diagonal (weights a) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, turn, weights, Fin.sum_univ_succ] <;> ring

/-- The common weighted matrix for all completions of the two-triangle construction. -/
private def projection (a b x y : K) : Matrix (Fin 7) (Fin 7) K :=
  frame a b x y * ((3 / 7 : K) • diagonal (weights a) * (frame a b x y).transpose)

omit [CharZero K] in
private theorem projection_symmetric (a b x y : K) :
    (projection a b x y).transpose = projection a b x y := by
  simp only [projection, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private theorem projection_idempotent {a b x y : K}
    (heights : a ^ 2 + b ^ 2 = 4 / 9)
    (norm : (1 - a ^ 2) * (x ^ 2 + 3 * y ^ 2) = 1 - b ^ 2) :
    projection a b x y * projection a b x y = projection a b x y := by
  let F := frame a b x y
  let E := (3 / 7 : K) • diagonal (weights a) * F.transpose
  change F * E * (F * E) = F * E
  calc
    F * E * (F * E) = F * (E * F) * E := by simp only [Matrix.mul_assoc]
    _ = F * E := by rw [weighted_frame_operator heights norm, Matrix.mul_one]

private theorem projection_orbit_invariant (a b x y : K) (i j : Fin 7) :
    projection a b x y (orbit i) (orbit j) = projection a b x y i j := by
  have h : (projection a b x y).submatrix orbit orbit = projection a b x y := by
    let F := frame a b x y
    let W := diagonal (weights a)
    let F' := F.submatrix orbit id
    have hF : F' = F * turn := orbit_frame a b x y
    change (F * ((3 / 7 : K) • W * F.transpose)).submatrix orbit orbit =
      F * ((3 / 7 : K) • W * F.transpose)
    suffices (F * W * F.transpose).submatrix orbit orbit = F * W * F.transpose by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
      change (3 / 7 : K) • (F * W * F.transpose).submatrix orbit orbit =
        (3 / 7 : K) • (F * W * F.transpose)
      rw [this]
    calc
      (F * W * F.transpose).submatrix orbit orbit = F' * W * F'.transpose := by
        rw [Matrix.submatrix_mul (F * W) F.transpose orbit id orbit Function.bijective_id,
          Matrix.submatrix_mul F W orbit id id Function.bijective_id]
        simp [F', Matrix.mul_assoc, Matrix.transpose_submatrix]
      _ = F * (turn * W * (turn : Matrix (Fin 3) (Fin 3) K).transpose) * F.transpose := by
        simp only [hF, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F * W * F.transpose := by rw [turn_preserves_weights]
  exact congrArg (fun M : Matrix (Fin 7) (Fin 7) K => M i j) h

private theorem projection_diagonal {a b x y : K}
    (norm : (1 - a ^ 2) * (x ^ 2 + 3 * y ^ 2) = 1 - b ^ 2) (i : Fin 7) :
    projection a b x y i i = 3 / 7 := by
  rw [projection, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_apply,
    Matrix.mul_apply]
  fin_cases i <;>
    simp [Matrix.mul_diagonal, frame, weights, Fin.sum_univ_succ] <;>
    (solve | linear_combination norm | ring)

/-- A solution of the quadratic norm equation gives a fixed seven-slot projection. -/
theorem fixed_projection_of_norm {a b x y : K}
    (heights : a ^ 2 + b ^ 2 = 4 / 9)
    (norm : (1 - a ^ 2) * (x ^ 2 + 3 * y ^ 2) = 1 - b ^ 2) :
    ∃ P : Matrix (Fin 7) (Fin 7) K, FixedProjection P :=
  ⟨projection a b x y, projection_symmetric _ _ _ _, projection_idempotent heights norm,
    projection_diagonal norm, projection_orbit_invariant _ _ _ _⟩

/-- Equivalently, it suffices for the product of the squared horizontal lengths to be a norm. -/
theorem fixed_projection_of_horizontal_product {a b x y : K}
    (heights : a ^ 2 + b ^ 2 = 4 / 9) (ha : 1 - a ^ 2 ≠ 0)
    (norm : x ^ 2 + 3 * y ^ 2 = (1 - a ^ 2) * (1 - b ^ 2)) :
    ∃ P : Matrix (Fin 7) (Fin 7) K, FixedProjection P := by
  apply fixed_projection_of_norm (x := x / (1 - a ^ 2)) (y := y / (1 - a ^ 2)) heights
  rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, norm]
  field_simp

/-- The fixed locus has a real point with heights zero and two thirds. -/
theorem real_fixed_projection :
    ∃ P : Matrix (Fin 7) (Fin 7) ℝ, FixedProjection P := by
  have hroot : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply fixed_projection_of_norm (a := 0) (b := 2 / 3) (x := Real.sqrt 5 / 3) (y := 0)
  · norm_num
  · norm_num [div_pow, hroot]

end D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle
