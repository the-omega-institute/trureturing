/- GID: D5/S3/LinearAlgebra/Matrix/HermitianCommutatorEnergy
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/HermitianCommutatorEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Frobenius commutator energies of explicit Hermitian matrix units. -/

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis

/-! The normalized off-diagonal Hermitian matrix units have explicit commutator
energies determined by the overlap of their supports. The Frobenius norm
is the raw sum of squared entry norms, with no dimension-dependent scaling. -/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace D5.S3.LinearAlgebra.Matrix.HermitianCommutatorEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {α A : Type*} [Fintype α] [DecidableEq α]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A]

/-- A normalized off-diagonal Hermitian matrix unit. -/
def edgeUnit (i j : α) (q : A) : Matrix α α A :=
  (Real.sqrt 2)⁻¹ • (single i j q + single j i (star q))

omit [DecidableEq α] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
/-- The Frobenius norm squared is the sum over the actual matrix entries. -/
theorem frobenius_sq (M : Matrix α α A) : ‖M‖^2 = ∑ i, ∑ j, ‖M i j‖^2 := by
  change ‖WithLp.toLp 2 (fun i => WithLp.toLp 2 (M i))‖^2 = _
  simp [PiLp.norm_sq_eq_of_L2]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem single_sq (i j : α) (q : A) :
    ‖(single i j q : Matrix α α A)‖^2 = ‖q‖^2 := by
  rw [frobenius_sq]
  simp [single_apply, apply_ite (fun v : A => ‖v‖^2), ite_and]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem two_single_sq (i j k l : α) (q p : A) (hik : i ≠ k) :
    ‖(single i j q + single k l p : Matrix α α A)‖^2 = ‖q‖^2 + ‖p‖^2 := by
  have h (x y : α) :
      ‖(single i j q + single k l p : Matrix α α A) x y‖^2 =
        ‖(single i j q : Matrix α α A) x y‖^2 +
        ‖(single k l p : Matrix α α A) x y‖^2 := by
    by_cases hix : i = x
    · have hkx : k ≠ x := fun h => hik (hix.trans h.symm)
      simp [single_apply, hix, hkx]
    · simp [single_apply, hix]
  rw [frobenius_sq]
  simp_rw [h, Finset.sum_add_distrib, ← frobenius_sq]
  rw [single_sq, single_sq]

private theorem root_factor : ((Real.sqrt 2)⁻¹)^2 = (1/2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

omit [DecidableEq α] [StarRing A] [NormedStarGroup A] in
private theorem comm_smul_left (c : ℝ) (X Y : Matrix α α A) :
    (c • X) * Y - Y * (c • X) = c • (X*Y - Y*X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

omit [DecidableEq α] [StarRing A] [NormedStarGroup A] in
private theorem comm_smul_right (c : ℝ) (X Y : Matrix α α A) :
    X * (c • Y) - (c • Y) * X = c • (X*Y - Y*X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- A normalized off-diagonal matrix unit has squared norm equal to that of its scalar entry. -/
theorem edgeUnit_sq (i j : α) (hij : i ≠ j) (q : A) :
    ‖edgeUnit i j q‖^2 = ‖q‖^2 := by
  rw [edgeUnit, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root_factor,
    two_single_sq i j j i q (star q) hij, norm_star]
  ring

omit [Fintype α] [NormedStarGroup A] in
/-- Reversing the endpoints and conjugating the coefficient leaves a matrix unit unchanged. -/
theorem edgeUnit_reverse (i j : α) (q : A) :
    edgeUnit j i (star q) = edgeUnit i j q := by
  simp [edgeUnit, add_comm]

/-- The diagonal/edge contribution at a common vertex is the squared scalar norm. -/
theorem diagonal_edge_energy (i j : α) (hij : i ≠ j) (q : A) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit i j q -
      edgeUnit i j q * single i i 1‖^2 = ‖q‖^2 := by
  rw [edgeUnit, comm_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i i (1 : A) : Matrix α α A) * (single i j q + single j i (star q)) -
        (single i j q + single j i (star q)) * single i i 1 =
      single i j q + single j i (-star q) := by
    simp [mul_add, add_mul, hij, Ne.symm hij, sub_eq_add_neg, single_neg]
  rw [he, two_single_sq i j j i q (-star q) hij, norm_neg, norm_star]
  ring

omit [NormedStarGroup A] in
/-- Disjoint diagonal/edge supports commute. -/
theorem diagonal_disjoint_energy (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (q : A) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit j k q -
      edgeUnit j k q * single i i 1‖^2 = 0 := by
  simp [edgeUnit, mul_add, add_mul, hij, hik, Ne.symm hij, Ne.symm hik]

/-- Two units on the same edge contribute the sum of the squared diagonal differences,
with the factor one quarter from the two normalized matrix units. -/
theorem same_edge_energy (i j : α) (hij : i ≠ j) (q p : A) :
    ‖edgeUnit i j q * edgeUnit i j p - edgeUnit i j p * edgeUnit i j q‖^2 =
      (‖q * star p - p * star q‖^2 + ‖star q * p - star p * q‖^2) / 4 := by
  rw [edgeUnit, edgeUnit, comm_smul_left, comm_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i j q + single j i (star q) : Matrix α α A) *
        (single i j p + single j i (star p)) -
      (single i j p + single j i (star p)) * (single i j q + single j i (star q)) =
      single i i (q * star p - p * star q) +
        single j j (star q * p - star p * q) := by
    simp [mul_add, add_mul, hij, Ne.symm hij, sub_eq_add_neg, single_add, single_neg] <;> abel
  rw [he, two_single_sq i i j j _ _ hij]
  ring

/-- Two distinct edges incident at a common vertex contribute half the product
of the squared scalar norms. -/
theorem incident_edge_energy (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q p : A) :
    ‖edgeUnit i j q * edgeUnit i k p - edgeUnit i k p * edgeUnit i j q‖^2 =
      ‖q‖^2 * ‖p‖^2 / 2 := by
  rw [edgeUnit, edgeUnit, comm_smul_left, comm_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow]
  simp only [Real.norm_eq_abs, sq_abs, root_factor]
  have he :
      (single i j q + single j i (star q) : Matrix α α A) *
        (single i k p + single k i (star p)) -
      (single i k p + single k i (star p)) * (single i j q + single j i (star q)) =
      single j k (star q * p) + single k j (-(star p * q)) := by
    simp [mul_add, add_mul, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk,
      sub_eq_add_neg, single_neg]
  rw [he, two_single_sq j k k j _ _ hjk, norm_neg, norm_mul, norm_mul, norm_star, norm_star]
  ring

omit [NormedStarGroup A] in
/-- Disjoint edges commute for arbitrary scalar entries. -/
theorem disjoint_edge_energy (i j k l : α)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (q p : A) :
    ‖edgeUnit i j q * edgeUnit k l p - edgeUnit k l p * edgeUnit i j q‖^2 = 0 := by
  simp [edgeUnit, mul_add, add_mul,
    hik, hil, hjk, hjl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]

end

end D5.S3.LinearAlgebra.Matrix.HermitianCommutatorEnergy
