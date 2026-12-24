/- GID: D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Omitted-factor polynomials give the signed and absolute inverse count-matrix entries. -/

import D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
import Mathlib.Algebra.Polynomial.Homogenize

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients

open Finset Matrix Polynomial BinaryLudersCountRecovery

variable {n : ℕ}

/-- The omitted-factor polynomial gives the signed inverse coefficients of one row. -/
def signedPolynomial (nodes : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Polynomial ℝ :=
  ∏ i ∈ univ.erase j, (C (1 - nodes i) * X - C (nodes i))

private theorem homogenize_linear (a b : ℝ) :
    (C a * X - C b).homogenize 1 =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C b * MvPolynomial.X 1 := by
  apply homogenize_eq_of_isHomogeneous
  · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  · simp

private theorem eval_homogenized (p : Polynomial ℝ) (n : ℕ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (p.homogenize n) =
      ∑ k : Fin (n + 1), p.coeff k * x ^ (k : ℕ) * y ^ (n - k) := by
  let f (k : ℕ) := p.coeff k * x ^ k * y ^ (n - k)
  change _ = ∑ k : Fin (n + 1), f k
  rw [Fin.sum_univ_eq_sum_range]
  simp only [homogenize, _root_.map_sum, MvPolynomial.eval_monomial]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k _
  simp [f, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

private theorem signed_eval (nodes : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (x : ℝ) :
    (∑ k : Fin (n + 1), (signedPolynomial nodes j).coeff k *
      x ^ (k : ℕ) * (1 - x) ^ (n - k)) = ∏ i ∈ univ.erase j, (x - nodes i) := by
  rw [← eval_homogenized, signedPolynomial]
  have hN : (∑ _i ∈ univ.erase j, 1) = n := by simp
  have hp (i : Fin (n + 1)) (_ : i ∈ univ.erase j) :
      (C (1 - nodes i) * X - C (nodes i)).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le (1 - nodes i) 1)
      (show (C (nodes i)).natDegree ≤ 0 by simp))
  have hh := homogenize_finsetProd (n := fun _ => 1) hp
  rw [hN] at hh
  rw [hh]
  simp_rw [homogenize_linear, _root_.map_prod]
  apply prod_congr rfl
  intro i _
  simp
  ring

private theorem signed_entry (nodes : Fin (n + 1) → ℝ) (hnodes : StrictMono nodes)
    (j k : Fin (n + 1)) :
    (countMatrix n nodes)⁻¹ j k = (signedPolynomial nodes j).coeff k /
      ((n.choose k : ℝ) * ∏ i ∈ univ.erase j, (nodes j - nodes i)) := by
  let d (q : Fin (n + 1)) := ∏ i ∈ univ.erase q, (nodes q - nodes i)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun q l =>
    (signedPolynomial nodes q).coeff l / ((n.choose l : ℝ) * d q)
  suffices (countMatrix n nodes)⁻¹ = M by rw [this]
  apply Matrix.inv_eq_left_inv
  ext q l
  have hchoose (i : Fin (n + 1)) : (n.choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (i : ℕ) ≤ n)).ne'
  have hd : d q ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr fun h => (mem_erase.mp hi).1 (hnodes.injective h).symm
  calc
    (M * countMatrix n nodes) q l =
      (∑ k : Fin (n + 1), (signedPolynomial nodes q).coeff k *
        nodes l ^ (k : ℕ) * (1 - nodes l) ^ (n - k)) / d q := by
          rw [Matrix.mul_apply, sum_div]
          apply sum_congr rfl
          intro i _
          dsimp [M, countMatrix]
          field_simp [hchoose i, hd]
    _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) q l := by
      rw [signed_eval]
      by_cases h : q = l
      · subst l
        simp [d, hd]
      · have hz : (∏ i ∈ univ.erase q, (nodes l - nodes i)) = 0 := by
          apply prod_eq_zero (i := l) (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)
          exact sub_self (nodes l)
        rw [Matrix.one_apply, ite_eq_right h, hz, zero_div]

/-- With spectral values in the unit interval, this omitted-factor polynomial has
nonnegative coefficients giving the absolute inverse entries. -/
def absolutePolynomial (nodes : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Polynomial ℝ :=
  ∏ i ∈ univ.erase j, (C (1 - nodes i) * X + C (nodes i))

private theorem linear_coeff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ (C a * X + C b).coeff k := by
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  split_ifs <;> simp_all

private theorem coeff_negnorm {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (k : ℕ) :
    |(∏ i ∈ s, (C (a i) * X - C (b i))).coeff k| =
      (∏ i ∈ s, (C (a i) * X + C (b i))).coeff k := by
  have hnon (t : Finset ι) (ht : t ⊆ s) (m : ℕ) :
      0 ≤ (∏ i ∈ t, (C (a i) * X + C (b i))).coeff m := by
    classical
    induction t using Finset.induction_on generalizing m with
    | empty => simp [coeff_one]; split_ifs <;> norm_num
    | @insert i t hi ih =>
      rw [prod_insert hi, coeff_mul]
      apply sum_nonneg
      intro pair _
      exact mul_nonneg (linear_coeff_nonneg (ha i (ht (mem_insert_self _ _)))
        (hb i (ht (mem_insert_self _ _))) _) (ih (fun _ hj => ht (mem_insert_of_mem hj)) _)
  have hf :
      (∏ i ∈ s, (C (a i) * X + C (b i))).comp (C (-1) * X) =
        C ((-1 : ℝ)^s.card) * (∏ i ∈ s, (C (a i) * X - C (b i))) := by
    rw [← coe_compRingHom_apply, _root_.map_prod]
    have hi (i : ι) :
        compRingHom (C (-1) * X) (C (a i) * X + C (b i)) =
          C (-1) * (C (a i) * X - C (b i)) := by
      simp [coe_compRingHom_apply]
      ring
    simp_rw [hi, prod_mul_distrib, prod_const, ← map_pow]
  have he := congrArg (fun p : Polynomial ℝ => |p.coeff k|) hf
  change |((∏ i ∈ s, (C (a i) * X + C (b i))).comp (C (-1) * X)).coeff k| =
    |(C ((-1 : ℝ)^s.card) * (∏ i ∈ s, (C (a i) * X - C (b i)))).coeff k| at he
  rw [comp_C_mul_X_coeff, coeff_C_mul] at he
  simpa [abs_mul, abs_pow, abs_of_nonneg (hnon s (fun _ h => h) k)] using he.symm

/-- The signed inverse formula for ordered real nodes, with an absolute formula
when the nodes are in the unit interval. -/
theorem inverse_entries (nodes : Fin (n + 1) → ℝ) (hnodes : StrictMono nodes)
    (j k : Fin (n + 1)) :
    let entry := (countMatrix n nodes)⁻¹ j k
    let gap := ∏ i ∈ univ.erase j, (nodes j - nodes i)
    entry = (signedPolynomial nodes j).coeff k / ((n.choose k : ℝ) * gap) ∧
    ((∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) →
      |entry| = (absolutePolynomial nodes j).coeff k / ((n.choose k : ℝ) * |gap|)) := by
  dsimp only
  refine ⟨signed_entry nodes hnodes j k, ?_⟩
  intro hunit
  rw [signed_entry nodes hnodes j k, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.choose k)]
  rw [signedPolynomial, absolutePolynomial,
    coeff_negnorm _ _ _ (fun i _ => sub_nonneg.mpr (hunit i).2) (fun i _ => (hunit i).1)]

#print axioms inverse_entries

end D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
