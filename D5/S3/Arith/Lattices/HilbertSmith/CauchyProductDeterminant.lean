/- GID: D5/S3/Arith/Lattices/HilbertSmith/CauchyProductDeterminant
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/HilbertSmith/CauchyProductDeterminant
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: The signed product Cauchy determinant has a continuous normalized coefficient. -/

import D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The signed product Cauchy determinant -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant

open CauchyDeterminant Finset

private theorem differences_scale {k : ℕ} (s : ℝ) (p : Fin k → ℝ) :
    orderedDifferences (fun j => s * p j) =
      s ^ k.choose 2 * orderedDifferences p := by
  induction k with
  | zero => simp [orderedDifferences]
  | succ k ih =>
    have split (x : Fin (k + 1) → ℝ) :
        orderedDifferences x =
          (∏ j : Fin k, (x j.succ - x 0)) * orderedDifferences (fun j => x j.succ) := by
      unfold orderedDifferences
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      simp only [Fin.prod_Ioi_succ]
    rw [split, split p, ih, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    simp only [← mul_sub, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    change _ = (s ^ k * s ^ k.choose 2) * _
    ring

private theorem differences_reciprocal {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy : ∀ i, y i ≠ 0) :
    (∏ i, (-y i) ^ k) * orderedDifferences (fun i => (-y i)⁻¹) =
      orderedDifferences y := by
  have hmat : Matrix.projVandermonde (fun _ => 1) (fun i => -y i) =
      Matrix.diagonal (fun i => (-y i) ^ k) *
        Matrix.vandermonde (fun i => (-y i)⁻¹) := by
    ext i j
    rw [Matrix.projVandermonde_apply_of_ne_zero (neg_ne_zero.mpr (hy i)),
      Matrix.diagonal_mul, Matrix.vandermonde_apply, one_pow, one_mul, inv_pow, div_eq_mul_inv]
  calc
    _ = (Matrix.diagonal (fun i => (-y i) ^ k) *
        Matrix.vandermonde (fun i => (-y i)⁻¹)).det := by
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
      rfl
    _ = _ := by
      rw [← hmat, Matrix.det_projVandermonde]
      simp [orderedDifferences, sub_eq_add_neg, add_comm]

/-- The reciprocal product left after extracting the signed power and the
two Vandermonde factors from the determinant. -/
def normalizedFactor {k : ℕ} (y p : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∏ i, ∏ j, (1 + t * p j * y i)⁻¹

/-- The normalized reciprocal product extends to zero with value one.
The determinant after extracting the signed power has a strictly positive
coefficient on increasing arrays whenever all entry denominators are positive. -/
theorem signed_minor_factorization {k : ℕ} (y p : Fin k → ℝ) :
    let g := normalizedFactor y p
    g 0 = 1 ∧ ContinuousAt g 0 ∧
      (∀ t : ℝ, (∀ i, y i ≠ 0) → (∀ i j, 1 + t * p j * y i ≠ 0) →
        (Matrix.of (fun i j => (1 + t * p j * y i)⁻¹)).det =
          (-t) ^ (k * (k - 1) / 2) * (orderedDifferences p * orderedDifferences y * g t)) ∧
      (∀ t : ℝ, StrictMono p → StrictMono y → (∀ i j, 0 < 1 + t * p j * y i) →
        0 < orderedDifferences p * orderedDifferences y * g t) := by
  dsimp only [normalizedFactor]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro j _
    exact (by fun_prop : ContinuousAt (fun t : ℝ => 1 + t * p j * y i) 0).inv₀ (by simp)
  · intro t hy hden
    cases k with
    | zero => simp [Matrix.det_fin_zero, orderedDifferences]
    | succ k =>
      let s : Fin (k + 1) → ℝ := fun i => -y i
      let z : Fin (k + 1) → ℝ := fun j => -t * p j
      have hs (i) : s i ≠ 0 := neg_ne_zero.mpr (hy i)
      have hsum (i j) : (s i)⁻¹ + z j = (1 + t * p j * y i) / s i := by
        dsimp [s, z]
        field_simp [hy i]
        ring
      have hmat : cauchyMatrix (fun i => (s i)⁻¹) z =
          Matrix.diagonal s *
            Matrix.of (fun i j => (1 + t * p j * y i)⁻¹) := by
        ext i j
        rw [Matrix.diagonal_mul, Matrix.of_apply]
        change ((s i)⁻¹ + z j)⁻¹ = _
        rw [hsum, inv_div, div_eq_mul_inv]
      have hD : cauchyDenominator (fun i => (s i)⁻¹) z =
          (∏ i, ∏ j, (1 + t * p j * y i)) / (∏ i, s i) ^ (k + 1) := by
        unfold cauchyDenominator
        simp_rw [hsum, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
      have hS : (∏ i, s i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hs i
      have hQ : (∏ i, ∏ j, (1 + t * p j * y i)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => hden i j
      have hc := det_cauchyMatrix (fun i => (s i)⁻¹) z
        (fun i j => hsum i j ▸ div_ne_zero (hden i j) (hs i))
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, hD, differences_scale,
        Nat.choose_two_right] at hc
      have hv : (∏ i, s i) ^ k * orderedDifferences (fun i => (s i)⁻¹) =
          orderedDifferences y := by
        simpa only [prod_pow] using differences_reciprocal y hy
      simp only [prod_inv_distrib]
      apply (mul_left_cancel₀ hS)
      rw [hc, ← hv, pow_succ (∏ i, s i) k]
      field_simp
  · intro t hp hy hden
    exact mul_pos
      (mul_pos
        (prod_pos fun _ _ => prod_pos fun _ h => sub_pos.mpr (hp (mem_Ioi.mp h)))
        (prod_pos fun _ _ => prod_pos fun _ h => sub_pos.mpr (hy (mem_Ioi.mp h))))
      (prod_pos fun i _ => prod_pos fun j _ => inv_pos.mpr (hden i j))

end D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant
