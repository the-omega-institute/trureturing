/- GID: D5/S3/LinearAlgebra/Matrix/GaussianDDVVComplexRepresentation
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/GaussianDDVVComplexRepresentation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The standard complex quaternion representation halves the GSE quotient. -/

import D5.S3.LinearAlgebra.Matrix.GaussianDDVV

/-! The quaternionic representation in §3.2 of arXiv:2402.01085v1
preserves matrix multiplication and doubles the squared Frobenius norm.
The resulting ordinary complex Frobenius quotient is half the raw one. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped Quaternion Matrix.Norms.Frobenius

namespace D5.S3.LinearAlgebra.Matrix.GaussianDDVVComplexRepresentation

open HermitianCommutatorEnergy HermitianCommutatorCount GaussianDDVV

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The two-by-two complex block of the quaternion z+w*j. -/
def scalarBlock (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
     ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

private theorem scalarBlock_add (q p : ℍ[ℝ]) :
    scalarBlock (q+p) = scalarBlock q + scalarBlock p := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [scalarBlock] <;> ring

private theorem scalarBlock_zero : scalarBlock (0 : ℍ[ℝ]) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [scalarBlock]

private theorem scalarBlock_mul (q p : ℍ[ℝ]) :
    scalarBlock (q*p) = scalarBlock q * scalarBlock p := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [scalarBlock, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem scalarBlock_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    scalarBlock (∑ i ∈ s, f i) = ∑ i ∈ s, scalarBlock (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalarBlock_zero]
  | insert a s ha ih => simp [Finset.sum_insert, ha, scalarBlock_add, ih]

private theorem scalarBlock_norm (q : ℍ[ℝ]) :
    ‖scalarBlock q‖^2 = 2 * ‖q‖^2 := by
  have hq : ‖q‖^2 = Quaternion.normSq q := by
    rw [Quaternion.normSq_eq_norm_mul_self, pow_two]
  rw [frobenius_sq, hq, Quaternion.normSq_def']
  simp [← Complex.normSq_eq_norm_sq, Fin.sum_univ_two, scalarBlock, Complex.normSq_apply]
  ring

variable {α : Type*} [Fintype α]

/-- Standard block representation on the complex space of dimension 2n,
with scalar-block indices first in the product type. -/
def complexRepresentation (M : Matrix α α ℍ[ℝ]) :
    Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  Matrix.of (fun i j => scalarBlock (M i.2 j.2) i.1 j.1)

/-- The standard complex representation preserves multiplication. -/
theorem representation_mul (X Y : Matrix α α ℍ[ℝ]) :
    complexRepresentation (X * Y) = complexRepresentation X * complexRepresentation Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [complexRepresentation, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    scalarBlock_sum, Matrix.sum_apply, scalarBlock_mul]
  rw [Finset.sum_comm]

omit [Fintype α] in
private theorem representation_sub (X Y : Matrix α α ℍ[ℝ]) :
    complexRepresentation (X - Y) = complexRepresentation X - complexRepresentation Y := by
  have h (q p : ℍ[ℝ]) : scalarBlock (q-p) = scalarBlock q - scalarBlock p := by
    apply eq_sub_of_add_eq
    rw [← scalarBlock_add, sub_add_cancel]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [complexRepresentation, h]

/-- The standard complex representation doubles the raw Frobenius norm squared. -/
theorem representation_norm (X : Matrix α α ℍ[ℝ]) :
    ‖complexRepresentation X‖^2 = 2 * ‖X‖^2 := by
  rw [frobenius_sq, frobenius_sq]
  simp only [Fintype.sum_prod_type, complexRepresentation, Matrix.of_apply]
  let f (a b : Fin 2) (i j : α) := ‖scalarBlock (X i j) a b‖^2
  change (∑ a, ∑ i, ∑ b, ∑ j, f a b i j) = 2 * ∑ i, ∑ j, ‖X i j‖^2
  calc
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      dsimp only [f]
      simp_rw [← frobenius_sq, scalarBlock_norm, ← Finset.mul_sum]
      rw [frobenius_sq X]

/-- The ordinary complex Frobenius quotient of represented matrices is exactly
half the quaternionic quotient, including the zero sample. -/
theorem quotient_half {ρ : Type*} [Fintype ρ] (B : ρ → Matrix α α ℍ[ℝ]) :
    ddvv (fun r => complexRepresentation (B r)) = ddvv B / 2 := by
  unfold ddvv
  simp_rw [← representation_mul, ← representation_sub, representation_norm, ← Finset.mul_sum]
  by_cases h : (∑ r, ‖B r‖^2) = 0
  · simp [h]
  · field_simp [h]

/-- GSE in the ordinary complex Frobenius norm on the standard 2n-dimensional
complex representation, for every positive n and m. -/
theorem gse_complex_expectation (n m : ℕ) [NeZero n] [NeZero m]
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (Fin m × UnitIndex (Fin n) (Fin 4)),
      ddvv (fun r => complexRepresentation (sample quaternionBasis (σ • z) r))
        ∂gaussianCoordinates _) =
      let d : ℝ := n + 4 * n.choose 2
      2 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2)) := by
  simp_rw [quotient_half]
  rw [integral_div, gse_expectation n m σ hσ]
  dsimp only
  ring

end

end D5.S3.LinearAlgebra.Matrix.GaussianDDVVComplexRepresentation
