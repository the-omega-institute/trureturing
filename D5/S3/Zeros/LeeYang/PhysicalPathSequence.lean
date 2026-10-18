/- GID: D5/S3/Zeros/LeeYang/PhysicalPathSequence
   generality: G
   mirror-B: D5/B/S3/Zeros/LeeYang/PhysicalPathSequence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every positive split sequence on a boundary path has unit-circle zeros. -/

import D5.S3.Zeros.LeeYang.PhysicalPathBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Polynomial Finset

namespace D5.S3.Zeros.LeeYang.PhysicalPathSequence

noncomputable def pathPolynomial (b : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  (1 - X) * ∑ l ∈ Icc 1 (b - 1), C (v l) * (1 - X ^ l) * (1 + X ^ (b + 1 - l))

private noncomputable def seed (b : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ l ∈ Icc 1 (b - 1), C (v l) * ∑ j ∈ range l, X ^ j

private lemma seed_degree (b : ℕ) (v : ℕ → ℝ) : (seed b v).natDegree ≤ b - 2 := by
  apply natDegree_sum_le_of_forall_le
  intro l hl
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro j hj
  simp only [natDegree_X_pow]
  have := (mem_Icc.mp hl).2
  have := mem_range.mp hj
  omega

private lemma seed_geometric (b : ℕ) (v : ℕ → ℝ) (z : ℂ) :
    (1 - z) * aeval z (seed b v) =
      ∑ l ∈ Icc 1 (b - 1), (v l : ℂ) * (1 - z ^ l) := by
  simp only [seed, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [mul_left_comm, mul_neg_geom_sum]
  simp

private lemma seed_stable (b : ℕ) (hb : 2 ≤ b) (v : ℕ → ℝ)
    (hv : ∀ l ∈ Icc 1 (b - 1), 0 < v l) (z : ℂ) (hz : ‖z‖ < 1) :
    aeval z (seed b v) ≠ 0 := by
  have hne : (Icc 1 (b - 1)).Nonempty := ⟨1, by simp; omega⟩
  have hs : 0 < ∑ l ∈ Icc 1 (b - 1), v l := sum_pos (fun l hl => hv l hl) hne
  have hlt : ‖∑ l ∈ Icc 1 (b - 1), (v l : ℂ) * z ^ l‖ <
      ∑ l ∈ Icc 1 (b - 1), v l := by
    apply lt_of_le_of_lt (norm_sum_le _ _)
    apply sum_lt_sum_of_nonempty hne
    intro l hl
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv l hl)]
    have hp : ‖z‖ ^ l < 1 := pow_lt_one₀ (norm_nonneg _) hz (by
      have := (mem_Icc.mp hl).1
      omega)
    nlinarith [hv l hl]
  intro hzero
  have heq := seed_geometric b v z
  rw [hzero, mul_zero] at heq
  have he : (∑ l ∈ Icc 1 (b - 1), (v l : ℂ) * z ^ l) =
      ((∑ l ∈ Icc 1 (b - 1), v l : ℝ) : ℂ) := by
    push_cast
    have hg : (∑ l ∈ Icc 1 (b - 1), (v l : ℂ)) -
        (∑ l ∈ Icc 1 (b - 1), (v l : ℂ) * z ^ l) = 0 := by
      simpa only [mul_sub, mul_one, sum_sub_distrib] using heq.symm
    exact (sub_eq_zero.mp hg).symm
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hlt
  exact lt_irrefl _ hlt

private lemma summand_completion (b l : ℕ) (hl : l ≤ b) (z : ℂ) (hz : z ≠ 0) :
    (1 - z) ^ 2 * ((∑ j ∈ range l, z ^ j) + z ^ b * ∑ j ∈ range l, (z⁻¹) ^ j) =
      (1 - z) * (1 - z ^ l) * (1 + z ^ (b + 1 - l)) := by
  have hgeom := mul_neg_geom_sum z l
  have hgeom' := mul_neg_geom_sum z⁻¹ l
  have hinv : (1 - z) * (∑ j ∈ range l, (z⁻¹) ^ j) =
      -z * (1 - (z⁻¹) ^ l) := by
    calc
      _ = -z * ((1 - z⁻¹) * ∑ j ∈ range l, (z⁻¹) ^ j) := by
        field_simp
        ring
      _ = _ := by rw [hgeom']
  have hp : z ^ (b + 1) * (z⁻¹) ^ l = z ^ (b + 1 - l) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz),
      ← pow_add, Nat.sub_add_cancel (by omega : l ≤ b + 1)]
  calc
    _ = (1 - z) * ((1 - z) * (∑ j ∈ range l, z ^ j) +
        z ^ b * ((1 - z) * ∑ j ∈ range l, (z⁻¹) ^ j)) := by ring
    _ = (1 - z) * ((1 - z ^ l) - z ^ (b + 1) * (1 - (z⁻¹) ^ l)) := by
      rw [hgeom, hinv, pow_succ]
      ring
    _ = _ := by
      have hx : z ^ l * z ^ (b + 1 - l) = z ^ (b + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : l ≤ b + 1)]
      linear_combination (1 - z) * hp + (1 - z) * hx

private lemma path_completion (b : ℕ) (hb : 2 ≤ b) (v : ℕ → ℝ) (z : ℂ) :
    aeval z (pathPolynomial b v) = (1 - z) ^ 2 *
      (aeval z (seed b v) + z ^ b * aeval z⁻¹ (seed b v)) := by
  by_cases hz : z = 0
  · subst z
    have hb0 : b ≠ 0 := by omega
    simp only [pathPolynomial, seed, map_mul, map_sub, map_one, aeval_X, map_sum,
      aeval_C, map_pow, map_add, sub_zero, one_mul, zero_pow hb0, zero_mul, add_zero,
      one_pow]
    apply sum_congr rfl
    intro l hl
    have hl0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    have hexp : b + 1 - l ≠ 0 := by have := (mem_Icc.mp hl).2; omega
    simp [hl0, hexp]
  · simp only [pathPolynomial, seed, map_mul, map_sub, map_one, aeval_X, map_sum,
      aeval_C, map_pow, map_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro l hl
    have h := summand_completion b l (by have := (mem_Icc.mp hl).2; omega) z hz
    linear_combination -(v l : ℂ) * h

/-- Strictly positive, possibly asymmetric split sequences on every boundary path. -/
theorem positive_path_roots (b : ℕ) (hb : 2 ≤ b) (v : ℕ → ℝ)
    (hv : ∀ l ∈ Icc 1 (b - 1), 0 < v l) (z : ℂ)
    (hz : ((pathPolynomial b v).map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ = 1 := by
  by_cases hz1 : z = 1
  · simp [hz1]
  have hs := seed_stable b hb v hv
  have hroot : aeval z (pathPolynomial b v) = 0 := by
    simpa [IsRoot, eval_map_algebraMap] using hz
  rw [path_completion b hb v z] at hroot
  have hfactor : (1 - z) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz1))
  exact PhysicalPathBoundary.reciprocal_completion (seed b v) hs b
    (lt_of_le_of_lt (seed_degree b v) (by omega)) z ((mul_eq_zero.mp hroot).resolve_left hfactor)

end D5.S3.Zeros.LeeYang.PhysicalPathSequence
