/- GID: D5/S3/QuadraticForms/RationalSchurPivots
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/RationalSchurPivots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact recursive rational Schur pivot acceptance characterizes real positive definiteness. -/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuadraticForms.RationalSchurPivots

open scoped BigOperators Matrix

/-- Remove the first coordinate by Schur elimination. The lower-column
entries give both factors in the update for a symmetric matrix. -/
@[expose] public def schurTail {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => A i.succ j.succ - A i.succ 0 * A j.succ 0 / A 0 0

/-- Exact rational arithmetic with an immediate rejection at a nonpositive
pivot. The empty matrix has no pivot to reject. -/
@[expose] public def check : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Bool
  | 0, _ => true
  | n+1, A => if 0 < A 0 0 then check n (schurTail A) else false

/-- Entrywise rational-to-real cast. -/
@[expose] public def realMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

private theorem tail_symm {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin (n+1)) (Fin (n+1)) F} (h : A.IsSymm) :
    (schurTail A).IsSymm := by
  ext i j
  change A j.succ i.succ - A j.succ 0 * A i.succ 0 / A 0 0 =
    A i.succ j.succ - A i.succ 0 * A j.succ 0 / A 0 0
  rw [h.apply i.succ j.succ, mul_comm (A j.succ 0) (A i.succ 0)]

private theorem real_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (h : A.IsSymm) : (realMatrix A).IsSymm := by
  ext i j
  exact congrArg (fun a : ℚ => (a : ℝ)) (h.apply i j)

private theorem cast_tail {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    realMatrix (schurTail A) = schurTail (realMatrix A) := by
  ext i j
  simp [realMatrix, schurTail]

private def quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

private theorem quadratic_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic A x = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def coupling {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, A i.succ 0 * y i

private theorem split_head {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (h : A.IsSymm) (a : ℝ) (y : Fin n → ℝ) :
    quadratic A (Fin.cons a y) =
      A 0 0 * a^2 + 2*a*coupling A y + quadratic (A.submatrix Fin.succ Fin.succ) y := by
  simp only [quadratic, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.submatrix_apply]
  rw [Finset.sum_add_distrib]
  have hrow : (∑ j : Fin n, a * A 0 j.succ * y j) = a * coupling A y := by
    rw [coupling, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [h.apply j.succ 0]
    ring
  have hcol : (∑ i : Fin n, y i * A i.succ 0 * a) = a * coupling A y := by
    rw [coupling, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrow, hcol]
  ring

private theorem split_schur {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsSymm) (hp : A 0 0 ≠ 0) (a : ℝ) (y : Fin n → ℝ) :
    quadratic A (Fin.cons a y) =
      A 0 0 * (a + coupling A y / A 0 0)^2 + quadratic (schurTail A) y := by
  have htail : quadratic (schurTail A) y =
      quadratic (A.submatrix Fin.succ Fin.succ) y - (coupling A y)^2 / A 0 0 := by
    simp only [quadratic, schurTail, Matrix.submatrix_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib, coupling, pow_two, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [split_head hA, htail]
  field_simp
  ring

private theorem posDef_step {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : A.IsSymm) :
    A.PosDef ↔ 0 < A 0 0 ∧ (schurTail A).PosDef := by
  constructor
  · intro h
    have hp := h.diag_pos (i := (0 : Fin (n+1)))
    refine ⟨hp, Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (tail_symm hA)) ?_⟩
    intro y hy
    let x : Fin (n+1) → ℝ := Fin.cons (-(coupling A y / A 0 0)) y
    have hx : x ≠ 0 := by
      intro hz
      apply hy
      funext i
      exact congrFun hz i.succ
    have hpos := h.dotProduct_mulVec_pos hx
    rw [← quadratic_eq, show x = Fin.cons (-(coupling A y / A 0 0)) y by rfl,
      split_schur hA hp.ne'] at hpos
    simpa [quadratic_eq] using hpos
  · rintro ⟨hp,ht⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA) ?_
    intro x hx
    let a := x 0
    let y := Fin.tail x
    have he : Fin.cons a y = x := Fin.cons_self_tail x
    rw [← quadratic_eq, ← he, split_schur hA hp.ne']
    by_cases hy : y = 0
    · have ha : a ≠ 0 := by
        intro hz
        apply hx
        rw [← he, hy, hz]
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hy]
      simp only [coupling, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_div, add_zero, quadratic]
      exact mul_pos hp (sq_pos_of_ne_zero ha)
    · have hpos := ht.dotProduct_mulVec_pos hy
      rw [← quadratic_eq] at hpos
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) hpos

/-- For symmetric rational input, all exact recursive Schur pivots are
strictly positive exactly when the real matrix is positive definite. -/
public theorem check_iff_posDef :
    ∀ n : ℕ,
      let observe : Matrix (Fin n) (Fin n) ℚ → Bool := check n
      ∀ A : Matrix (Fin n) (Fin n) ℚ, A.IsSymm →
        (observe A = true ↔ (realMatrix A).PosDef) := by
  intro n
  dsimp only
  induction n with
  | zero =>
    intro A hA
    simp only [check, true_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (real_symm hA)) ?_
    intro x hx
    exact False.elim (hx (Subsingleton.elim _ _))
  | succ n ih =>
    intro A hA
    rw [posDef_step (real_symm hA), ← cast_tail]
    simp only [check, realMatrix, Rat.cast_pos]
    by_cases hp : 0 < A 0 0
    · simpa [hp] using ih (schurTail A) (tail_symm hA)
    · simp [hp]

end D5.S3.QuadraticForms.RationalSchurPivots
