/- GID: D5/S3/Zeros/FiniteBessel/ReverseRows
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/ReverseRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Descending row products and coordinate filling in a fixed matrix algebra. -/
import OmegaBuild.Commands
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section
open Matrix Classical

namespace FiniteBesselReverseRows

variable {I F : Type*} [Fintype I] [LinearOrder I] [Semiring F]

/-- The strictly upper part of one actual row, in the fixed ambient matrix algebra. -/
def rowNil (i : I) (r : I → F) : Matrix I I F :=
  fun a b => if a = i ∧ i < b then r b else 0

/-- Descending row order kills every cross term, including the equal-row case. -/
theorem rowNil_mul_of_le (i j : I) (r s : I → F) (hji : j ≤ i) :
    rowNil i r * rowNil j s = 0 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · have hkj : k ≠ j := ne_of_gt (lt_of_le_of_lt hji hik)
    simp [rowNil, hkj]
  · simp [rowNil, hik]

private theorem rowNil_mul_sum (i : I) (r : I → I → F) (L : List I)
    (hL : ∀ j ∈ L, j ≤ i) :
    rowNil i (r i) * (L.map (fun j => rowNil j (r j))).sum = 0 := by
  revert hL
  induction L with
  | nil => intro _; simp
  | cons j L ih =>
    intro hL
    have hj : j ≤ i := hL j (by simp)
    have htail : ∀ k ∈ L, k ≤ i := fun k hk => hL k (by simp [hk])
    rw [List.map_cons, List.sum_cons, mul_add, rowNil_mul_of_le i j (r i) (r j) hj,
      ih htail, add_zero]

/-- The reversed row product is literal coordinate filling; no trailing matrix inverse
or triangular parameter correction occurs. -/
theorem reverse_rows_prod (L : List I) (r : I → I → F)
    (hL : L.Pairwise (fun i j => j ≤ i)) :
    (L.map (fun i => (1 : Matrix I I F) + rowNil i (r i))).prod =
      1 + (L.map (fun i => rowNil i (r i))).sum := by
  revert hL
  induction L with
  | nil => intro _; simp
  | cons i L ih =>
    intro hL
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hL
    have hz := rowNil_mul_sum i r L hhead
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih htail]
    simp only [mul_add, add_mul, one_mul, mul_one, hz, add_zero]
    abel

end FiniteBesselReverseRows
