/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q5SmallCriticalComponent
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Symmetric]
   utility: none
   digest: Small positive Gram eigenvectors are ruled out by explicit row weights. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! For the ordinary bipartite adjacency block `B`, square the eigen-equations
on one side and compare `B * Bᵀ` against explicit weights. -/

set_option autoImplicit false

namespace Q5SmallCriticalComponent

open scoped BigOperators Matrix

theorem gram_mulVec_eq_five {L R : Type*} [Fintype L] [Fintype R]
    (B : Matrix L R ℝ) {v : L → ℝ} {u : R → ℝ}
    (hv : B *ᵥ u = Real.sqrt 5 • v) (hu : Bᵀ *ᵥ v = Real.sqrt 5 • u) :
    (B * Bᵀ) *ᵥ v = (5 : ℝ) • v := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hv, smul_smul, hs]

/-- A strict weighted row bound at one index rules out a positive eigenvector
at five when the weighted row bound is weak at every index. -/
theorem no_positive_eigenvector_of_weight {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} {v w : ι → ℝ} (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hle : ∀ i, (K *ᵥ w) i ≤ 5 * w i) (hlt : ∃ i, (K *ᵥ w) i < 5 * w i) :
    False := by
  classical
  obtain ⟨i, hi⟩ := hlt
  have hsum : (∑ j, v j * (K *ᵥ w) j) < ∑ j, v j * (5 * w j) :=
    Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hpos j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hpos i)⟩
  have hsym : v ⬝ᵥ (K *ᵥ w) = w ⬝ᵥ (K *ᵥ v) := by
    simpa only [hK.eq] using Matrix.dotProduct_transpose_mulVec K v w
  have heq : (∑ j, v j * (K *ᵥ w) j) = ∑ j, v j * (5 * w j) := calc
    _ = w ⬝ᵥ (K *ᵥ v) := hsym
    _ = _ := by
      rw [hv, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      change w j * (5 * v j) = v j * (5 * w j)
      ac_rfl
  exact (ne_of_lt hsum) heq

/-- The constant weight forces equality in each row when all row sums are at most five. -/
theorem rowSums_eq_five {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {v : ι → ℝ}
    (hK : K.IsSymm) (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hle : ∀ i, (∑ j, K i j) ≤ 5) (i : ι) : (∑ j, K i j) = 5 := by
  by_contra hne
  exact no_positive_eigenvector_of_weight (w := fun _ => 1) hK hpos hv
    (fun j => by simpa [Matrix.mulVec_apply_eq_sum] using hle j)
    ⟨i, by simpa [Matrix.mulVec_apply_eq_sum] using lt_of_le_of_ne (hle i) hne⟩

/-- With at most two off-diagonal ones in each row, a positive eigenvector at
five forces every left vertex to have degree three and two distinct two-step neighbours. -/
theorem diag_eq_three_and_offDiag_sum_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {v : ι → ℝ} (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hdiag : ∀ i, K i i ≤ 3)
    (hoff : ∀ i, (∑ j ∈ Finset.univ.erase i, K i j) ≤ 2) (i : ι) :
    K i i = 3 ∧ (∑ j ∈ Finset.univ.erase i, K i j) = 2 := by
  have hsplit (j : ι) := Finset.sum_erase_add Finset.univ (K j) (Finset.mem_univ j)
  have hle (j : ι) : (∑ k, K j k) ≤ 5 := by
    rw [← hsplit j]
    linarith only [hdiag j, hoff j]
  have heq := rowSums_eq_five hK hpos hv hle i
  rw [← hsplit i] at heq
  constructor <;> linarith only [heq, hdiag i, hoff i]

private theorem no_positive_eigenvector_of_majorant {ι : Type*} [Fintype ι]
    {K M : Matrix ι ι ℝ} {v w : ι → ℝ} (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hKM : ∀ i j, K i j ≤ M i j) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, (M *ᵥ w) i ≤ 5 * w i) (i : ι) (hlt : (M *ᵥ w) i < 5 * w i) :
    False := by
  have hmul (j : ι) : (K *ᵥ w) j ≤ (M *ᵥ w) j := by
    simp only [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hKM j k) (hw k)
  exact no_positive_eigenvector_of_weight hK hpos hv
    (fun j => (hmul j).trans (hle j)) ⟨i, lt_of_le_of_lt (hmul i) hlt⟩

section FourRows

variable {K : Matrix (Fin 4) (Fin 4) ℝ} {v : Fin 4 → ℝ}

/-- Row zero is the star centre. The weight is two at the centre and one at each leaf. -/
theorem no_positive_eigenvector_star (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hKM : ∀ i j, K i j ≤ (!![3, 1, 1, 1; 1, 3, 0, 0; 1, 0, 3, 0; 1, 0, 0, 3] :
      Matrix (Fin 4) (Fin 4) ℝ) i j) : False := by
  refine no_positive_eigenvector_of_majorant (w := ![2, 1, 1, 1]) hK hpos hv hKM ?_ ?_ 0 ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  · intro i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- Row zero meets both other triangle vertices and the pendant vertex in row three.
Here its diagonal is at most two, so the constant weight has a strict pendant row. -/
theorem no_positive_eigenvector_triangle_pendant_low_centre (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hKM : ∀ i j, K i j ≤ (!![2, 1, 1, 1; 1, 3, 1, 0; 1, 1, 3, 0; 1, 0, 0, 3] :
      Matrix (Fin 4) (Fin 4) ℝ) i j) : False := by
  refine no_positive_eigenvector_of_majorant (w := fun _ => 1) hK hpos hv hKM ?_ ?_ 3 ?_
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- Row two is the triangle vertex whose diagonal is at most two. The weight
`(10, 8, 6, 5)` gives the strict comparison `49 < 50` at row zero. -/
theorem no_positive_eigenvector_triangle_pendant (hK : K.IsSymm)
    (hpos : ∀ i, 0 < v i) (hv : K *ᵥ v = (5 : ℝ) • v)
    (hKM : ∀ i j, K i j ≤ (!![3, 1, 1, 1; 1, 3, 1, 0; 1, 1, 2, 0; 1, 0, 0, 3] :
      Matrix (Fin 4) (Fin 4) ℝ) i j) : False := by
  refine no_positive_eigenvector_of_majorant (w := ![10, 8, 6, 5]) hK hpos hv hKM ?_ ?_ 0 ?_
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  · intro i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]

end FourRows

end Q5SmallCriticalComponent
