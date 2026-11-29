/- GID: D5/S3/Zeros/Repulsion/SeparatedCauchyGram
   generality: G
   mirror-B: D5/B/S3/Zeros/Repulsion/SeparatedCauchyGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separated real frequencies have uniform exponential Gram distortion. -/

module

public import D5.S3.Zeros.Repulsion.CauchyGramBound
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.NumberTheory.ZetaValues

/-!
# Separated frequencies and exponential Gram bounds

Injective distance bins bound each reciprocal-square row by the Basel sum.
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace D5.S3.Zeros.Repulsion.SeparatedCauchyGram

private theorem positive_unit_packing {ι : Type*}
    (s : Finset ι) (d : ι → ℝ) (hd : ∀ j ∈ s, 1 ≤ d j)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 1 ≤ |d j - d k|) :
    ∑ j ∈ s, 1 / (d j) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  classical
  let bin : ι → ℕ := fun j => ⌊d j⌋₊
  have hlow (j) (hj : j ∈ s) : (bin j : ℝ) ≤ d j :=
    Nat.floor_le (by linarith [hd j hj])
  have hupp (j) : d j < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbin : Set.InjOn bin s := by
    intro j hj k hk heq
    by_contra hne
    have heq' : (bin j : ℝ) = (bin k : ℝ) := congrArg Nat.cast heq
    have hlt : |d j - d k| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hlow j hj, hlow k hk, hupp j, hupp k]
    exact (not_lt_of_ge (hsep j hj k hk hne)) hlt
  calc
    ∑ j ∈ s, 1 / (d j) ^ 2 ≤ ∑ j ∈ s, 1 / (bin j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hp : 0 < (bin j : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr (hd j hj))
      exact one_div_le_one_div_of_le (sq_pos_of_pos hp)
        ((sq_le_sq₀ hp.le (by linarith [hd j hj])).mpr (hlow j hj))
    _ = ∑ k ∈ s.image bin, 1 / (k : ℝ) ^ 2 :=
      (Finset.sum_image (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) hbin).symm
    _ ≤ Real.pi ^ 2 / 6 :=
      sum_le_hasSum (s.image bin) (fun k _ => by positivity) hasSum_zeta_two

private theorem unit_row_bound (n : ℕ) (x : Fin n → ℝ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) (i : Fin n) :
    ∑ j, ((x i - x j)⁻¹) ^ 2 ≤ Real.pi ^ 2 / 3 := by
  let right : Finset (Fin n) := univ.filter (fun j => x i < x j)
  let left : Finset (Fin n) := univ.filter (fun j => x j < x i)
  have hr := positive_unit_packing right (fun j => x j - x i) (by
    intro j hj
    have hj' : x i < x j := (mem_filter.mp hj).2
    have hne : j ≠ i := by intro h; subst j; exact lt_irrefl _ hj'
    simpa [abs_of_pos (sub_pos.mpr hj')] using hsep j i hne) (by
    intro j hj k hk hne
    simpa only [sub_sub_sub_cancel_right] using hsep j k hne)
  have hl := positive_unit_packing left (fun j => x i - x j) (by
    intro j hj
    have hj' : x j < x i := (mem_filter.mp hj).2
    have hne : i ≠ j := by intro h; subst j; exact lt_irrefl _ hj'
    simpa [abs_of_pos (sub_pos.mpr hj')] using hsep i j hne) (by
    intro j hj k hk hne
    have he : (x i - x j) - (x i - x k) = x k - x j := by ring
    rw [he, abs_sub_comm]
    exact hsep j k hne)
  have hsplit : (∑ j, ((x i - x j)⁻¹) ^ 2) =
      (∑ j ∈ right, 1 / (x j - x i) ^ 2) +
        ∑ j ∈ left, 1 / (x i - x j) ^ 2 := by
    simp only [right, left, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · simp [h, not_lt.mpr h.le, inv_pow, one_div, sub_sq_comm]
    · simp [h]
    · simp [h, not_lt.mpr h.le, inv_pow, one_div]
  rw [hsplit]
  linarith

private theorem separated_row_bound (n : ℕ) (x : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j|) (i : Fin n) :
    3 * (∑ j, ((x i - x j)⁻¹) ^ 2) ≤ (Real.pi / δ) ^ 2 := by
  have hy : ∀ j k, j ≠ k → 1 ≤ |x j / δ - x k / δ| := by
    intro j k hjk
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact (le_div_iff₀ hδ).mpr (by simpa using hsep j k hjk)
  have hb := unit_row_bound n (fun j => x j / δ) hy i
  have he : (∑ j, (((x i / δ) - (x j / δ))⁻¹) ^ 2) =
      δ ^ 2 * ∑ j, ((x i - x j)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_div, inv_div]
    simp [div_eq_mul_inv, mul_pow]
  rw [he] at hb
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  nlinarith

/-- Pairwise separated real frequencies control the complete finite exponential
Gram error on every oriented real interval, uniformly in cardinality. -/
theorem exponential_gram_distortion_of_separated (n : ℕ) (x : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (c : Fin n → ℂ) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ j, c j * Complex.exp ((x j : ℂ) * t * Complex.I)‖ ^ 2) -
      (b - a) * ∑ j, ‖c j‖ ^ 2| ≤ (2 * Real.pi / δ) * ∑ j, ‖c j‖ ^ 2 := by
  have hx : Function.Injective x := by
    intro i j heq
    by_contra hne
    have h := hsep i j hne
    rw [heq, sub_self, abs_zero] at h
    linarith
  have h := CauchyGramBound.exponential_gram_distortion_le n x hx (Real.pi / δ)
    (div_nonneg Real.pi_pos.le hδ.le) (separated_row_bound n x δ hδ hsep) c a b
  convert h using 1; ring

#print axioms exponential_gram_distortion_of_separated

end D5.S3.Zeros.Repulsion.SeparatedCauchyGram
