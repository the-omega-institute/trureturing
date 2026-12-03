/- GID: D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.PosDef]
   utility: none
   digest: Sharp finite spectral defect and the exact positive c=72 composition bound. -/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Omega original.

The finite spectral inequality is proved from interval bounds alone, without
assuming a fractional-defect estimate. Its exact c=72 specialization uses only
nonnegativity, the cap 147257/27 and trace 1151936965252974428/3.
The matrix consequence concerns the Gram polynomial of the composition.
The analytic identification with actual VOA modes is a separate obligation;
no extremal VOA is constructed or assumed to exist by these finite theorems.

proof_shape: content. The two carry cases in the fractional-part induction
give nonnegative defects 2*r*x and 2*(1-r)*(1-x). This estimate is the live
escape witness for the exact composition certificate.
admission_basis: escape-witness.
-/

public section

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Moonshine.OriginalWeightSixCompositionSpectrum

open Matrix
open scoped BigOperators

private theorem defect_add (a x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    Int.fract (a + x) * (1 - Int.fract (a + x)) ≤
      Int.fract a * (1 - Int.fract a) + x * (1 - x) := by
  rw [← Int.fract_fract_add a x]
  have hr₀ := Int.fract_nonneg a
  have hr₁ := Int.fract_lt_one a
  by_cases h : Int.fract a + x < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
    nlinarith [mul_nonneg hr₀ hx.1]
  · have hf : Int.fract (Int.fract a + x) = Int.fract a + x - 1 := by
      rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hf]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - Int.fract a)
      (by linarith : 0 ≤ 1 - x)]

/-- The sharp fractional-defect bound for every finite family in the closed unit interval. -/
theorem finite_spectral_defect {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    Int.fract (∑ i ∈ s, x i) * (1 - Int.fract (∑ i ∈ s, x i)) ≤
      ∑ i ∈ s, x i * (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have h := defect_add (∑ j ∈ s, x j) (x i) (hx i (Finset.mem_insert_self i s))
    simp only [Finset.sum_insert hi, add_comm (x i)]
    exact h.trans (by linarith)

/-- At the exact c=72 trace, every nonnegative capped finite spectrum has a
strictly positive composition polynomial, with the sharp rational lower bound. -/
theorem c72_spectral_certificate {ι : Type*} (s : Finset ι) (k : ι → ℝ)
    (hk : ∀ i ∈ s, 0 ≤ k i ∧ k i ≤ 147257 / 27)
    (htrace : ∑ i ∈ s, k i = 1151936965252974428 / 3) :
    390548675 / 27 ≤ ∑ i ∈ s, ((147257 / 6) * k i - (9 / 2) * k i ^ 2) ∧
      0 < ∑ i ∈ s, ((147257 / 6) * k i - (9 / 2) * k i ^ 2) := by
  have hx : ∀ i ∈ s, 0 ≤ k i / (147257 / 27) ∧ k i / (147257 / 27) ≤ 1 := by
    intro i hi
    constructor
    · exact div_nonneg (hk i hi).1 (by norm_num)
    · exact (div_le_one (by norm_num : (0 : ℝ) < 147257 / 27)).mpr (hk i hi).2
  have h := finite_spectral_defect s (fun i => k i / (147257 / 27)) hx
  have hsum : ∑ i ∈ s, k i / (147257 / 27) =
      (85681261878320412 / 1217 : ℝ) := by
    rw [← Finset.sum_div, htrace]
    norm_num
  have hfloor : ⌊(85681261878320412 / 1217 : ℝ)⌋ = (70403666292785 : ℤ) := by
    rw [Int.floor_eq_iff]
    norm_num
  have hfract : Int.fract (85681261878320412 / 1217 : ℝ) = 1067 / 1217 := by
    rw [Int.fract, hfloor]
    norm_num
  rw [hsum, hfract] at h
  have hscale : (∑ i ∈ s, ((147257 / 6) * k i - (9 / 2) * k i ^ 2)) =
      ((9 / 2) * (147257 / 27) ^ 2 : ℝ) *
        ∑ i ∈ s, (k i / (147257 / 27)) * (1 - k i / (147257 / 27)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hb : (390548675 / 27 : ℝ) ≤
      ∑ i ∈ s, ((147257 / 6) * k i - (9 / 2) * k i ^ 2) := by
    rw [hscale]
    convert mul_le_mul_of_nonneg_left h
      (by norm_num : (0 : ℝ) ≤ (9 / 2) * (147257 / 27) ^ 2) using 1
    norm_num
  exact ⟨hb, lt_of_lt_of_le (by norm_num) hb⟩

private theorem trace_square_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : K.IsHermitian) :
    (K ^ 2).trace = ∑ i, hK.eigenvalues i ^ 2 := by
  conv_lhs => rw [hK.spectral_theorem, ← map_pow]
  simp [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.diagonal_pow]

/-- Hermitian matrix form: the trace of the actual Gram polynomial is bounded
below from positivity, the spectral cap and the exact first trace. -/
theorem c72_matrix_certificate {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (hcap : ∀ i, hK.isHermitian.eigenvalues i ≤ 147257 / 27)
    (htrace : K.trace = 1151936965252974428 / 3) :
    390548675 / 27 ≤ ((147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2).trace ∧
      0 < ((147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2).trace := by
  have hfirst : K.trace = ∑ i, hK.isHermitian.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hK.isHermitian.trace_eq_sum_eigenvalues
  have ht : ∑ i, hK.isHermitian.eigenvalues i = 1151936965252974428 / 3 := by
    rw [← hfirst, htrace]
  have h := c72_spectral_certificate Finset.univ hK.isHermitian.eigenvalues
    (fun i _ => ⟨hK.eigenvalues_nonneg i, hcap i⟩) ht
  simpa only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← trace_square_eq_sum K hK.isHermitian,
    ← hfirst] using h

private theorem polynomial_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : K.IsHermitian) :
    (147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2 =
      Unitary.conjStarAlgAut ℝ _ hK.eigenvectorUnitary
        (Matrix.diagonal (fun i => (147257 / 6) * hK.eigenvalues i -
          (9 / 2) * hK.eigenvalues i ^ 2)) := by
  conv_lhs => rw [hK.spectral_theorem]
  rw [← map_pow, ← map_smul, ← map_smul, ← map_sub]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_pow, RCLike.ofReal_real_eq_id, smul_eq_mul]
  · simp [Matrix.diagonal_pow, hij]

/-- Positivity of the composition polynomial itself forces the spectral cap. -/
private theorem cap_of_polynomial_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : K.PosSemidef)
    (hp : ((147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2).PosSemidef)
    (i : n) : hK.isHermitian.eigenvalues i ≤ 147257 / 27 := by
  have hU := Unitary.isUnit_coe (U := hK.isHermitian.eigenvectorUnitary)
  rw [polynomial_spectral K hK.isHermitian, Unitary.conjStarAlgAut_apply,
    hU.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff] at hp
  have hpoly := hp i
  have hk := hK.eigenvalues_nonneg i
  by_contra h
  have hgt : (147257 / 27 : ℝ) < hK.isHermitian.eigenvalues i := lt_of_not_ge h
  have hprod := mul_pos (by linarith : 0 < hK.isHermitian.eigenvalues i)
    (by linarith : 0 < (9 / 2 : ℝ) * hK.isHermitian.eigenvalues i - 147257 / 6)
  nlinarith

/-- If H has the composition Gram polynomial of a positive semidefinite K
with the exact c=72 trace, its Gram trace has the exact lower bound and H is nonzero.
No cap or fractional-defect conclusion is assumed. -/
theorem c72_composition_nonzero {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (K : Matrix n n ℝ) (H : Matrix m n ℝ) (hK : K.PosSemidef)
    (htrace : K.trace = 1151936965252974428 / 3)
    (hgram : Hᴴ * H = (147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2) :
    390548675 / 27 ≤ (Hᴴ * H).trace ∧ 0 < (Hᴴ * H).trace ∧ H ≠ 0 := by
  have hp : ((147257 / 6 : ℝ) • K - (9 / 2 : ℝ) • K ^ 2).PosSemidef := by
    rw [← hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self H
  obtain ⟨hb, hpos⟩ := c72_matrix_certificate K hK
    (cap_of_polynomial_posSemidef K hK hp) htrace
  rw [← hgram] at hb hpos
  refine ⟨hb, hpos, ?_⟩
  intro hz
  simp [hz] at hpos

end D5.S3.VertexAlgebra.Moonshine.OriginalWeightSixCompositionSpectrum
