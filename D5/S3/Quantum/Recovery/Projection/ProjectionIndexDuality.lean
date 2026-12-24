/- GID: D5/S3/Quantum/Recovery/Projection/ProjectionIndexDuality
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ProjectionIndexDuality
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact Gram residual, projection-index product bound and finite binomial turn comparison. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace ProjectionIndex

/-- Exact Gram-determinant residual in the direction of the second vector. -/
theorem gram_residual {I : Type*} (s : Finset I) (h m : I → ℝ) :
    let A := ∑ i ∈ s, h i ^ 2
    let B := ∑ i ∈ s, m i ^ 2
    let C := ∑ i ∈ s, h i * m i
    ∑ i ∈ s, (B * h i - C * m i)^2 = B * (A * B - C^2) := by
  dsimp only
  calc
    _ = ∑ i ∈ s, ((∑ j ∈ s, m j ^ 2)^2 * h i ^ 2 -
        2 * (∑ j ∈ s, m j ^ 2) * (∑ j ∈ s, h j * m j) * (h i*m i) +
        (∑ j ∈ s, h j * m j)^2 * m i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      ring

theorem gram_product_bound {I : Type*} (s : Finset I) (h m : I → ℝ) :
    (∑ i ∈ s, h i * m i)^2 ≤ (∑ i ∈ s, h i^2) * ∑ i ∈ s, m i^2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s h m

/-- Equality exactly when the two multiplicity/dimension vectors are proportional. -/
theorem gram_product_eq_iff {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h m : I → ℝ) (hm : ∀ i ∈ s, 0 < m i) :
    (∑ i ∈ s, h i * m i)^2 = (∑ i ∈ s, h i^2) * ∑ i ∈ s, m i^2 ↔
      ∃ c : ℝ, ∀ i ∈ s, h i = c*m i := by
  let A := ∑ i ∈ s, h i ^ 2
  let B := ∑ i ∈ s, m i ^ 2
  let C := ∑ i ∈ s, h i * m i
  change C^2 = A*B ↔ _
  have hB : 0 < B := Finset.sum_pos (fun i hi => pow_pos (hm i hi) _) hs
  have hres : (∑ i ∈ s, (B*h i-C*m i)^2) = B*(A*B-C^2) := gram_residual s h m
  constructor
  · intro he
    have hz : (∑ i ∈ s, (B*h i-C*m i)^2) = 0 := by rw [hres, he, sub_self, mul_zero]
    refine ⟨C/B, ?_⟩
    intro i hi
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sq_nonneg (B*h j-C*m j))).mp hz i hi
    have hz' : B*h i-C*m i = 0 := by nlinarith
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hB.ne').2
    linarith only [hz']
  · rintro ⟨c,hc⟩
    have hC : C = c*B := by
      unfold C B
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hc i hi]; ring
    have hA : A = c^2*B := by
      unfold A B
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [hc i hi]; ring
    rw [hA,hC]
    ring

theorem defect_compose (R S : ℝ) (hR : R ≠ 0) (hS : S ≠ 0) :
    1 - 1/(R*S) = (1-1/R) + (1/R)*(1-1/S) := by
  field_simp
  ring

theorem one_block_product (h m : ℝ) : (h*m)^2 = h^2*m^2 := by ring

/-- Dimension-product obstruction in normalized loss units. -/
theorem normalized_index_bound {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h m : I → ℝ) (hh : ∀ i ∈ s, 0 < h i) (hm : ∀ i ∈ s, 0 < m i) :
    let D := ∑ i ∈ s, h i*m i
    let A := ∑ i ∈ s, h i^2
    let B := ∑ i ∈ s, m i^2
    1 - 1/D^2 ≤ 1 - 1/(A*B) := by
  dsimp only
  have hD : 0 < ∑ i ∈ s, h i*m i := Finset.sum_pos (fun i hi => mul_pos (hh i hi) (hm i hi)) hs
  have hC := gram_product_bound s h m
  have hD2 : 0 < (∑ i ∈ s, h i*m i)^2 := pow_pos hD _
  have hrec := one_div_le_one_div_of_le hD2 hC
  linarith

theorem normalized_index_eq_iff {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (h m : I → ℝ) (hh : ∀ i ∈ s, 0 < h i) (hm : ∀ i ∈ s, 0 < m i) :
    let D := ∑ i ∈ s, h i*m i
    let A := ∑ i ∈ s, h i^2
    let B := ∑ i ∈ s, m i^2
    1 - 1/D^2 = 1 - 1/(A*B) ↔
      ∃ c : ℝ, ∀ i ∈ s, h i = c*m i := by
  dsimp only
  rw [← gram_product_eq_iff s hs h m hm]
  let D := ∑ i ∈ s, h i*m i
  let A := ∑ i ∈ s, h i^2
  let B := ∑ i ∈ s, m i^2
  change 1 - 1/D^2 = 1 - 1/(A*B) ↔ D^2=A*B
  have hD : 0 < D := Finset.sum_pos (fun i hi => mul_pos (hh i hi) (hm i hi)) hs
  have hA : 0 < A := Finset.sum_pos (fun i hi => pow_pos (hh i hi) _) hs
  have hB : 0 < B := Finset.sum_pos (fun i hi => pow_pos (hm i hi) _) hs
  constructor
  · intro he
    have hrec : 1/D^2 = 1/(A*B) := by linarith only [he]
    field_simp [hD.ne',hA.ne',hB.ne'] at hrec
    linarith only [hrec]
  · intro he
    rw [he]

#print axioms normalized_index_eq_iff

theorem one_block_normalized (h m : ℝ) :
    1 - 1/(h*m)^2 = 1-1/(h^2*m^2) := by rw [mul_pow]

#print axioms normalized_index_bound
#print axioms one_block_normalized

/-- Exact natural-number comparison; the additive threshold avoids truncation at N=0. -/
theorem binomial_ratio_turn (N b : ℕ) (hb : b ≤ N) :
    (b+18)*(N-b) ≥ (b+1)*(N-b+13) ↔ 30*b+13 ≤ 17*N := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem binomial_ratio_turn_sub (N b : ℕ) (hN : 1 ≤ N) (hb : b ≤ N) :
    (b+18)*(N-b) ≥ (b+1)*(N-b+13) ↔ 30*b ≤ 17*N-13 := by
  rw [binomial_ratio_turn N b hb]
  omega

#print axioms gram_residual
#print axioms gram_product_bound
#print axioms gram_product_eq_iff
#print axioms defect_compose
#print axioms one_block_product
#print axioms binomial_ratio_turn
#print axioms binomial_ratio_turn_sub
end ProjectionIndex
