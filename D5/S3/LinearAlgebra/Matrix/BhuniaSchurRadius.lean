/- GID: D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/BhuniaSchurRadius
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Equality of Schur power numerical radii characterizes weighted permutation blocks. -/

/- Source: Bhunia, Damase and Khare, arXiv:2501.03638v2, Question 7.4 and Theorem 7.5.
   escape_witness: entrywise equality at a maximizing unit vector forces a reducing support
     with one modulus-one entry per row and column at the normalized scale.
   Direct frozen dependencies: none (pinned Mathlib only).
   admission_basis: open-problem-resolution (#37244; Proved).
   proof_shape: result derives the positive-power, fixed-exponent and block equivalences.
     exponent_two_sharp gives the exact two-dimensional boundary witness for result. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Bhunia, Damase and Khare, arXiv:2501.03638v2, Question 7.4 and Theorem 7.5. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace OmegaMath.BhuniaSchurRadius

private theorem gap_identity {ι : Type*} [Fintype ι]
    (b : ι → ι → ℝ) (u : ι → ℝ) (m : ℕ) (hu : ∑ i, u i ^ 2 = 1) :
    2 * (1 - ∑ i, ∑ j, b i j ^ m * u i * u j) =
      (∑ i, u i ^ 2 * (1 - ∑ j, b i j ^ 2)) +
      (∑ j, u j ^ 2 * (1 - ∑ i, b i j ^ 2)) +
      (∑ i, ∑ j, (b i j ^ 2 - b i j ^ m) * (u i ^ 2 + u j ^ 2)) +
      (∑ i, ∑ j, b i j ^ m * (u i - u j) ^ 2) := by
  have hterm (i j : ι) :
      (b i j ^ 2 - b i j ^ m) * (u i ^ 2 + u j ^ 2) +
        b i j ^ m * (u i - u j) ^ 2 =
      (u i ^ 2 * b i j ^ 2 + u j ^ 2 * b i j ^ 2) -
        2 * (b i j ^ m * u i * u j) := by ring
  have hsum :
      (∑ i, ∑ j, (b i j ^ 2 - b i j ^ m) * (u i ^ 2 + u j ^ 2)) +
        (∑ i, ∑ j, b i j ^ m * (u i - u j) ^ 2) =
      (∑ i, u i ^ 2 * ∑ j, b i j ^ 2) + (∑ j, u j ^ 2 * ∑ i, b i j ^ 2) -
        2 * (∑ i, ∑ j, b i j ^ m * u i * u j) := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, hterm]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [sum_comm (f := fun i j ↦ u j ^ 2 * b i j ^ 2)]
    simp only [← mul_sum]
  rw [add_assoc, hsum]
  simp only [mul_sub, mul_one, sum_sub_distrib, hu]
  ring


private theorem real_power_gap {ι : Type*} [Fintype ι]
    (b : ι → ι → ℝ) (u : ι → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hb : ∀ i j, 0 ≤ b i j) (hu : ∑ i, u i ^ 2 = 1)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) (hc : ∀ j, ∑ i, b i j ^ 2 ≤ 1) :
    (∑ i, ∑ j, b i j ^ m * u i * u j) ≤ 1 ∧
      ((1 ≤ ∑ i, ∑ j, b i j ^ m * u i * u j) →
          (∀ i, 0 < u i → ∑ j, b i j ^ 2 = 1) ∧
          (∀ i j, 0 < u i → b i j ^ 2 = b i j ^ m) ∧
          (∀ i j, b i j = 1 → u i = u j)) := by
  classical
  have hentry (i j : ι) : b i j ≤ 1 := by
    have h := (single_le_sum (f := fun j ↦ b i j ^ 2)
      (fun a _ ↦ sq_nonneg (b i a)) (mem_univ j)).trans (hr i)
    nlinarith [hb i j]
  have hp (i j : ι) : b i j ^ m ≤ b i j ^ 2 := by
    rw [show m = 2 + (m - 2) by omega, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hb i j) (hentry i j))
  have hrow (i : ι) : 0 ≤ u i ^ 2 * (1 - ∑ j, b i j ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hr i))
  have hcol (j : ι) : 0 ≤ u j ^ 2 * (1 - ∑ i, b i j ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hc j))
  have hpower (i j : ι) : 0 ≤ (b i j ^ 2 - b i j ^ m) * (u i ^ 2 + u j ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (hp i j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdiff (i j : ι) : 0 ≤ b i j ^ m * (u i - u j) ^ 2 :=
    mul_nonneg (pow_nonneg (hb i j) _) (sq_nonneg _)
  have hnrow := sum_nonneg fun i (_ : i ∈ univ) ↦ hrow i
  have hncol := sum_nonneg fun j (_ : j ∈ univ) ↦ hcol j
  have hnpower := sum_nonneg fun i (_ : i ∈ univ) ↦
    sum_nonneg fun j (_ : j ∈ univ) ↦ hpower i j
  have hndiff := sum_nonneg fun i (_ : i ∈ univ) ↦
    sum_nonneg fun j (_ : j ∈ univ) ↦ hdiff i j
  have hgap := gap_identity b u m hu
  refine ⟨by linarith, fun hge ↦ ?_⟩
  have hrow0 : ∑ i, u i ^ 2 * (1 - ∑ j, b i j ^ 2) = 0 := by linarith
  have hpower0 : ∑ i, ∑ j, (b i j ^ 2 - b i j ^ m) * (u i ^ 2 + u j ^ 2) = 0 := by
    linarith
  have hdiff0 : ∑ i, ∑ j, b i j ^ m * (u i - u j) ^ 2 = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hrow i)).mp hrow0 i (mem_univ i)
    rcases mul_eq_zero.mp h with h | h
    · exact False.elim ((pow_pos hi 2).ne' h)
    · linarith
  · intro i j hi
    have hi0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg fun j _ ↦ hpower i j)).mp hpower0 i (mem_univ i)
    have hij := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpower i j)).mp hi0 j (mem_univ j)
    rcases mul_eq_zero.mp hij with h | h
    · linarith
    · exact False.elim ((add_pos_of_pos_of_nonneg (pow_pos hi 2) (sq_nonneg (u j))).ne' h)
  · intro i j hij
    have hi0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg fun j _ ↦ hdiff i j)).mp hdiff0 i (mem_univ i)
    have hj0 := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hdiff i j)).mp hi0 j (mem_univ j)
    rw [hij, one_pow, one_mul] at hj0
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using hj0))

private theorem other_eq_zero {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (h : ∑ j, b j ^ 2 ≤ 1) {i : ι} (hi : b i = 1) {j : ι} (hj : j ≠ i) :
    b j = 0 := by
  classical
  have hs := sum_erase_add (s := (univ : Finset ι)) (fun j ↦ b j ^ 2) (mem_univ i)
  have hle : b j ^ 2 ≤ ∑ k ∈ univ.erase i, b k ^ 2 :=
    single_le_sum (fun k _ ↦ sq_nonneg (b k)) (mem_erase.mpr ⟨hj, mem_univ j⟩)
  rw [hi, one_pow] at hs
  have hz : b j ^ 2 = 0 := by nlinarith
  exact mul_self_eq_zero.mp (by simpa [pow_two] using hz)

private theorem support_permutation {ι : Type*} [Fintype ι]
    (b : ι → ι → ℝ) (u : ι → ℝ) (m : ℕ) (hm : 2 < m)
    (hb : ∀ i j, 0 ≤ b i j) (hu : ∑ i, u i ^ 2 = 1)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) (hc : ∀ j, ∑ i, b i j ^ 2 ≤ 1)
    (hge : 1 ≤ ∑ i, ∑ j, b i j ^ m * u i * u j) :
    ∃ σ : Equiv.Perm {i // 0 < u i},
      (∀ (i : {i // 0 < u i}), b i (σ i) = 1) ∧
      (∀ (i : {i // 0 < u i}) j, j ≠ (σ i : ι) → b i j = 0) ∧
      (∀ (i : {i // 0 < u i}) j, j ≠ (i : ι) → b j (σ i) = 0) := by
  classical
  obtain ⟨hrows, hpows, hvalues⟩ :=
    (real_power_gap b u m hm.le hb hu hr hc).2 hge
  have hbin (i : {i // 0 < u i}) (j : ι) : b i j = 0 ∨ b i j = 1 := by
    have hle := (single_le_sum (f := fun j ↦ b i j ^ 2)
      (fun k _ ↦ sq_nonneg (b i k)) (mem_univ j)).trans (hr i)
    have h₁ : b i j ≤ 1 := by nlinarith [hb i j]
    rcases (hb i j).eq_or_lt with h₀ | h₀
    · exact Or.inl h₀.symm
    rcases h₁.eq_or_lt with h₁ | h₁
    · exact Or.inr h₁
    exact False.elim ((pow_lt_pow_right_of_lt_one₀ h₀ h₁ hm).ne (hpows i j i.2).symm)
  have hex (i : {i // 0 < u i}) : ∃ j : {i // 0 < u i}, b i j = 1 := by
    have hnonzero : ∃ j, b i j = 1 := by
      by_contra! hn
      have hz (j : ι) : b i j = 0 := (hbin i j).resolve_right (hn j)
      simpa [hz] using hrows i i.2
    obtain ⟨j, hj⟩ := hnonzero
    exact ⟨⟨j, hvalues i j hj ▸ i.2⟩, hj⟩
  choose f hf using hex
  have hcol (i : {i // 0 < u i}) (j : ι) (hj : j ≠ i.val) : b j (f i) = 0 :=
    other_eq_zero (fun j ↦ b j (f i)) (hc (f i)) (hf i) hj
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hz := hcol i j (fun h ↦ hn (Subtype.ext h.symm))
    rw [hij, hf j] at hz
    norm_num at hz
  let σ := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨σ, hf, fun i j h ↦ other_eq_zero (b i) (hr i) (hf i) h, hcol⟩

/-- The entrywise power, including exponent zero. -/
def schurPower {ι : Type*} (A : Matrix ι ι ℂ) (m : ℕ) : Matrix ι ι ℂ :=
  fun i j ↦ A i j ^ m

private abbrev operator {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  toEuclideanCLM (n := ι) (𝕜 := ℂ) A

section Radius

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def quadratic (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℂ :=
  ⟪x, (operator A) x⟫_ℂ

/-- The supremum of the absolute quadratic form on the Euclidean unit sphere. -/
def numericalRadius (A : Matrix ι ι ℂ) : ℝ :=
  ⨆ x : Metric.sphere (0 : EuclideanSpace ℂ ι) 1, ‖quadratic A x‖

private theorem basis_unit (i : ι) : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [EuclideanSpace.single, apply_ite, ite_pow]

private theorem attained [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖quadratic A x‖ = numericalRadius A ∧
      ∀ y : EuclideanSpace ℂ ι, ‖y‖ = 1 → ‖quadratic A y‖ ≤ numericalRadius A := by
  let i : ι := Classical.choice ‹Nonempty ι›
  have hn : (Metric.sphere (0 : EuclideanSpace ℂ ι) 1).Nonempty :=
    ⟨EuclideanSpace.single i 1, by simp [basis_unit i]⟩
  have hcont : Continuous (fun x : EuclideanSpace ℂ ι ↦ ‖quadratic A x‖) :=
    (continuous_id.inner (operator A).continuous).norm
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMaxOn hn
    hcont.continuousOn
  have heq : numericalRadius A = ‖quadratic A x‖ := IsMaxOn.iSup_eq hx hmax
  exact ⟨x, by simpa using hx, heq.symm, fun y hy ↦ heq ▸ hmax (by simpa using hy)⟩

private theorem radius_le_norm [Nonempty ι] (A : Matrix ι ι ℂ) :
    numericalRadius A ≤ ‖A‖ := by
  obtain ⟨x, hx, hq, _⟩ := attained A
  rw [← hq]
  exact (norm_inner_le_norm x _).trans (by
    simpa [hx, l2_opNorm_toEuclideanCLM] using (operator A).le_opNorm x)

private theorem col_bound (A : Matrix ι ι ℂ) (hA : ‖A‖ ≤ 1) (j : ι) :
    ∑ i, ‖A i j‖ ^ 2 ≤ 1 := by
  let x := EuclideanSpace.single j (1 : ℂ)
  have hn : ‖(operator A) x‖ ≤ 1 := by
    simpa [x, basis_unit, l2_opNorm_toEuclideanCLM] using
      ((operator A).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hs := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn
  rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM] at hs
  simpa [x, EuclideanSpace.single, Matrix.mulVec_single] using hs

private theorem row_bound (A : Matrix ι ι ℂ) (hA : ‖A‖ ≤ 1) (i : ι) :
    ∑ j, ‖A i j‖ ^ 2 ≤ 1 := by
  simpa [Matrix.conjTranspose_apply] using col_bound Aᴴ (by rwa [l2_opNorm_conjTranspose]) i

private theorem quadratic_power_le (A : Matrix ι ι ℂ) (m : ℕ)
    (x : EuclideanSpace ℂ ι) :
    ‖quadratic (schurPower A m) x‖ ≤ ∑ i, ∑ j, ‖A i j‖ ^ m * ‖x.ofLp i‖ * ‖x.ofLp j‖ := by
  simp only [quadratic, PiLp.inner_apply, ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_)
  simp only [norm_mul, Complex.norm_conj, schurPower, norm_pow]
  exact le_of_eq (sum_congr rfl fun j _ ↦ by ring)

private theorem radius_power_le [Nonempty ι] (A : Matrix ι ι ℂ) (hA : ‖A‖ ≤ 1)
    (m : ℕ) (hm : 0 < m) : numericalRadius (schurPower A m) ≤ 1 := by
  by_cases h : m = 1
  · subst m
    have he : schurPower A 1 = A := by ext; simp [schurPower]
    rw [he]
    exact (radius_le_norm A).trans hA
  obtain ⟨x, hx, hq, _⟩ := attained (schurPower A m)
  have hn : ∑ i, ‖x.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  rw [← hq]
  exact (quadratic_power_le A m x).trans
    (real_power_gap (fun i j ↦ ‖A i j‖) (fun i ↦ ‖x.ofLp i‖) m (by omega)
      (fun _ _ ↦ norm_nonneg _) hn (row_bound A hA) (col_bound A hA)).1

private theorem radius_smul [Nonempty ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    numericalRadius (c • A) = ‖c‖ * numericalRadius A := by
  have h (x : EuclideanSpace ℂ ι) : ‖quadratic (c • A) x‖ = ‖c‖ * ‖quadratic A x‖ := by
    simp [quadratic, inner_smul_right]
  obtain ⟨x, hx, hqx, hxmax⟩ := attained (c • A)
  obtain ⟨y, hy, hqy, hymax⟩ := attained A
  apply le_antisymm
  · rw [← hqx, h]
    exact mul_le_mul_of_nonneg_left (hymax x hx) (norm_nonneg _)
  · rw [← hqy, ← h]
    exact hxmax y hy

omit [Fintype ι] [DecidableEq ι] in
private theorem power_smul (c : ℂ) (A : Matrix ι ι ℂ) (m : ℕ) :
    schurPower (c • A) m = c ^ m • schurPower A m := by
  ext i j
  simp [schurPower, Matrix.smul_apply, mul_pow]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem square_norm_subindex (q : κ ≃ ι) (x : EuclideanSpace ℂ ι) :
    ‖(toLp 2 (x.ofLp ∘ q) : EuclideanSpace ℂ κ)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact q.sum_comp (fun i ↦ ‖x.ofLp i‖ ^ 2)

private theorem submatrix_action (A : Matrix ι ι ℂ) (q : κ ≃ ι) (x : EuclideanSpace ℂ ι) :
    (operator (A.submatrix q q)) (toLp 2 (x.ofLp ∘ q)) =
      toLp 2 (((operator A) x).ofLp ∘ q) := by
  rw [toEuclideanCLM_toLp, submatrix_mulVec_equiv, ofLp_toEuclideanCLM]
  have he : (x.ofLp ∘ q) ∘ q.symm = x.ofLp := by
    funext i
    simp
  rw [he]

private theorem submatrix_norm_le (A : Matrix ι ι ℂ) (q : κ ≃ ι) :
    ‖A.submatrix q q‖ ≤ ‖A‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let x : EuclideanSpace ℂ ι := toLp 2 (y.ofLp ∘ q.symm)
  have hy : (toLp 2 (x.ofLp ∘ q) : EuclideanSpace ℂ κ) = y := by
    congr 1
    ext i
    simp [x]
  rw [← hy, submatrix_action, square_norm_subindex, square_norm_subindex]
  simpa [l2_opNorm_toEuclideanCLM] using (operator A).le_opNorm x

private theorem quadratic_submatrix (A : Matrix ι ι ℂ) (q : κ ≃ ι)
    (x : EuclideanSpace ℂ ι) :
    quadratic (A.submatrix q q) (toLp 2 (x.ofLp ∘ q)) = quadratic A x := by
  rw [quadratic, submatrix_action, quadratic]
  simp only [PiLp.inner_apply]
  exact q.sum_comp (fun i ↦ ⟪x.ofLp i, ((operator A) x).ofLp i⟫_ℂ)

private theorem radius_submatrix_le [Nonempty ι] [Nonempty κ] (A : Matrix ι ι ℂ) (q : κ ≃ ι) :
    numericalRadius (A.submatrix q q) ≤ numericalRadius A := by
  obtain ⟨y, hy, hqy, _⟩ := attained (A.submatrix q q)
  obtain ⟨_, _, _, hmax⟩ := attained A
  let x : EuclideanSpace ℂ ι := toLp 2 (y.ofLp ∘ q.symm)
  have hx : ‖x‖ = 1 := (square_norm_subindex q.symm y).trans hy
  have hyx : (toLp 2 (x.ofLp ∘ q) : EuclideanSpace ℂ κ) = y := by
    congr 1
    ext i
    simp [x]
  rw [← hqy, ← hyx, quadratic_submatrix]
  exact hmax x hx

private theorem radius_submatrix [Nonempty ι] [Nonempty κ] (A : Matrix ι ι ℂ) (q : κ ≃ ι) :
    numericalRadius (A.submatrix q q) = numericalRadius A := by
  refine le_antisymm (radius_submatrix_le A q) ?_
  have he : (A.submatrix q q).submatrix q.symm q.symm = A := by
    ext i j
    simp [Matrix.submatrix_apply]
  simpa [he] using radius_submatrix_le (A.submatrix q q) q.symm

end Radius

private theorem coordinate_similarity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (q : κ ≃ ι) :
    let Q : Matrix ι κ ℂ := q.symm.toPEquiv.toMatrix
    Qᴴ * A * Q = A.submatrix q q := by
  let Q : Matrix ι κ ℂ := q.symm.toPEquiv.toMatrix
  change Qᴴ * A * Q = A.submatrix q q
  have hQ : Q = (1 : Matrix ι ι ℂ).submatrix id q := by
    ext i j
    simp [Q, Matrix.submatrix_apply, Matrix.one_apply, Equiv.toPEquiv_apply,
      Equiv.symm_apply_eq]
  have hQadj : Qᴴ = (1 : Matrix ι ι ℂ).submatrix q id := by
    ext i j
    simp [hQ, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
      apply_ite, eq_comm]
  have hl : (1 : Matrix ι ι ℂ).submatrix q id * A = A.submatrix q id := by
    simpa using Matrix.submatrix_mul_equiv (1 : Matrix ι ι ℂ) A q (Equiv.refl ι) id
  rw [hQadj, hQ, hl]
  simpa using Matrix.submatrix_mul_equiv A (1 : Matrix ι ι ℂ) q (Equiv.refl ι) q

/-- A nonempty weighted permutation block and a Euclidean contraction at scale `s`.
The coordinate equivalence maps the new indices to the original indices. -/
def HasWeightedBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (_ : k ≤ n)
    (q : Fin k ⊕ Fin (n - k) ≃ Fin n) (σ : Equiv.Perm (Fin k))
    (d : Fin k → ℂ) (B : Matrix (Fin (n - k)) (Fin (n - k)) ℂ),
    let Q : Matrix (Fin n) (Fin k ⊕ Fin (n - k)) ℂ := q.symm.toPEquiv.toMatrix
    (∀ i, ‖d i‖ = 1) ∧ ‖B‖ ≤ 1 ∧
      Qᴴ * A * Q = (s : ℂ) • fromBlocks (diagonal d * σ.permMatrix ℂ) 0 0 B

private theorem weighted_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (d : ι → ℂ) (i j : ι) :
    (diagonal d * σ.permMatrix ℂ) i j = if j = σ i then d i else 0 := by
  simp [diagonal_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, mul_ite, eq_comm]

private theorem block_norm_right {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (h : ‖fromBlocks C 0 0 B‖ ≤ 1) : ‖B‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  let y : EuclideanSpace ℂ (ι ⊕ κ) := toLp 2 (Sum.elim 0 x.ofLp)
  have hy : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [y, Fintype.sum_sum_type]
  have hz : ‖(operator (fromBlocks C 0 0 B)) y‖ = ‖(operator B) x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [y, Fintype.sum_sum_type, fromBlocks_mulVec, Function.comp_def, Matrix.mulVec,
      dotProduct]
  have hle := (operator (fromBlocks C 0 0 B)).le_opNorm y
  rw [hz, hy, l2_opNorm_toEuclideanCLM] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem block_of_radius {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ‖A‖ ≤ 1) {m : ℕ} (hm : 2 < m) (heq : numericalRadius (schurPower A m) = 1) :
    HasWeightedBlock A 1 := by
  classical
  obtain ⟨x, hx, hq, _⟩ := attained (schurPower A m)
  rw [heq] at hq
  let u : Fin n → ℝ := fun i ↦ ‖x.ofLp i‖
  have hu : ∑ i, u i ^ 2 = 1 := by rw [← x.norm_sq_eq, hx, one_pow]
  obtain ⟨σ, hweight, hrow, hcol⟩ := support_permutation (fun i j ↦ ‖A i j‖) u m hm
    (fun _ _ ↦ norm_nonneg _) hu (row_bound A hA) (col_bound A hA)
    (hq ▸ quadratic_power_le A m x)
  let S : Set (Fin n) := {i | 0 < u i}
  have hS : Nonempty S := by
    by_contra h
    have hz (i : Fin n) : u i = 0 := by
      have hn : ¬ 0 < u i := fun hi ↦ h ⟨⟨i, hi⟩⟩
      exact (le_of_not_gt hn).antisymm (norm_nonneg _)
    simp [hz] at hu
  let k := Fintype.card S
  have hk : 0 < k := Fintype.card_pos_iff.mpr hS
  have hcard : k + Fintype.card (Sᶜ : Set (Fin n)) = n := by
    simpa [k, Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl S)
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let f : Fin (n - k) ≃ (Sᶜ : Set (Fin n)) :=
    (Fintype.equivFinOfCardEq (by omega)).symm
  let q := (Equiv.sumCongr e f).trans (Equiv.Set.sumCompl S)
  let τ : Equiv.Perm (Fin k) := (e.trans σ).trans e.symm
  let d : Fin k → ℂ := fun i ↦ A (e i) (σ (e i))
  let B : Matrix (Fin (n - k)) (Fin (n - k)) ℂ := A.submatrix
    (fun j ↦ (f j : Fin n)) (fun j ↦ (f j : Fin n))
  have hblocks : A.submatrix q q = fromBlocks (diagonal d * τ.permMatrix ℂ) 0 0 B := by
    ext (i | i) (j | j)
    · change A (e i) (e j) = _
      rw [fromBlocks_apply₁₁, weighted_apply]
      split_ifs with h
      · subst j
        simp [τ, d]
      · exact norm_eq_zero.mp (hrow (e i) (e j) fun he ↦
          h (e.injective (by simpa [τ] using Subtype.ext he)))
    · change A (e i) (f j) = 0
      exact norm_eq_zero.mp (hrow (e i) (f j) fun he ↦ (f j).2 (he ▸ (σ (e i)).2))
    · change A (f i) (e j) = 0
      have hσ := σ.apply_symm_apply (e j)
      have hz := hcol (σ.symm (e j)) (f i) (fun he ↦ (f i).2 (he ▸ (σ.symm (e j)).2))
      rwa [hσ, norm_eq_zero] at hz
    · rfl
  refine ⟨k, hk, by omega, q, τ, d, B, fun i ↦ hweight (e i), ?_, ?_⟩
  · exact block_norm_right _ B (hblocks ▸ (submatrix_norm_le A q).trans hA)
  · simpa [coordinate_similarity] using hblocks

private theorem quadratic_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1)
    {z : ℂ} (he : (operator A) x = z • x) :
    ‖quadratic A x‖ = ‖z‖ := by
  simp [quadratic, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]

private theorem weighted_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ (operator (diagonal d * σ.permMatrix ℂ)) x = z • x := by
  let C := diagonal d * σ.permMatrix ℂ
  have hiso (x : EuclideanSpace ℂ ι) : ‖(operator C) x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
    dsimp only [C]
    rw [← Matrix.mulVec_mulVec]
    simp_rw [Matrix.mulVec_diagonal, permMatrix_mulVec]
    simp only [Function.comp_apply, norm_mul, hd, one_mul]
    exact Equiv.sum_comp σ (fun i ↦ ‖x.ofLp i‖ ^ 2)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue
    ((operator C) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  have he : (operator C) y = z • y := Module.End.mem_eigenspace_iff.mp hy.1
  have hz1 : ‖z‖ = 1 := by
    have h := hiso y
    rw [he, norm_smul] at h
    exact (mul_eq_right₀ hn.ne').mp h
  refine ⟨(↑‖y‖⁻¹ : ℂ) • y, ?_, z, hz1, ?_⟩
  · simp [norm_smul, hn.ne']
  · rw [map_smul, he, smul_comm]

private theorem radius_blocks_ge {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (σ : Equiv.Perm ι) (d : ι → ℂ) (B : Matrix κ κ ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    1 ≤ numericalRadius (fromBlocks (diagonal d * σ.permMatrix ℂ) 0 0 B) := by
  let C := diagonal d * σ.permMatrix ℂ
  let M := fromBlocks C 0 0 B
  obtain ⟨x, hx, z, hz, hCx⟩ := weighted_eigenpair σ d hd
  let y : EuclideanSpace ℂ (ι ⊕ κ) := toLp 2 (Sum.elim x.ofLp 0)
  have hy : ‖y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [y, Fintype.sum_sum_type, ← EuclideanSpace.norm_sq_eq, hx]
  have he : (operator M) y = z • y := by
    apply WithLp.ofLp_injective
    rw [ofLp_toEuclideanCLM, ofLp_smul, fromBlocks_mulVec]
    have he := congrArg WithLp.ofLp hCx
    rw [ofLp_toEuclideanCLM, ofLp_smul] at he
    simp only [y, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_mulVec, add_zero, zero_add]
    ext (i | j)
    · change (C *ᵥ x.ofLp) i = (z • x.ofLp) i
      exact congrFun he i
    · simp [Pi.smul_apply, Matrix.mulVec, dotProduct]
  obtain ⟨_, _, _, hmax⟩ := attained M
  simpa [quadratic_of_eigenvector M y hy he, hz] using hmax y hy

private theorem block_power {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (σ : Equiv.Perm ι) (d : ι → ℂ) (B : Matrix κ κ ℂ) (m : ℕ) (hm : 0 < m) :
    schurPower (fromBlocks (diagonal d * σ.permMatrix ℂ) 0 0 B) m =
      fromBlocks (diagonal (fun i ↦ d i ^ m) * σ.permMatrix ℂ) 0 0 (schurPower B m) := by
  ext (i | i) (j | j)
  · simp only [schurPower, fromBlocks_apply₁₁, weighted_apply]
    split_ifs <;> simp [Nat.ne_of_gt hm]
  · simp [schurPower, Nat.ne_of_gt hm]
  · simp [schurPower, Nat.ne_of_gt hm]
  · rfl

private theorem radius_of_block {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ‖A‖ = 1) (h : HasWeightedBlock A 1) {m : ℕ} (hm : 0 < m) :
    numericalRadius (schurPower A m) = 1 := by
  obtain ⟨k, hk, _, q, σ, d, B, hd, _, hblocks⟩ := h
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [coordinate_similarity] at hblocks
  have hsub : (schurPower A m).submatrix q q = schurPower (A.submatrix q q) m := rfl
  refine le_antisymm (radius_power_le A hA.le m hm) ?_
  rw [← radius_submatrix (schurPower A m) q, hsub, hblocks, Complex.ofReal_one, one_smul,
    block_power σ d B m hm]
  exact radius_blocks_ge σ _ _ (by simp [norm_pow, hd])

/-- Question 7.4 and the single-exponent criterion. The third condition includes the zero matrix. -/
theorem result {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (m₀ : ℕ) (hm₀ : 3 ≤ m₀) :
    let allPowers := numericalRadius A = ‖A‖ ∧
      ∀ m : ℕ, 0 < m → numericalRadius (schurPower A m) = numericalRadius A ^ m
    let singlePower := numericalRadius (schurPower A m₀) = ‖A‖ ^ m₀
    let block := A = 0 ∨ HasWeightedBlock A ‖A‖
    (allPowers ↔ singlePower) ∧ (singlePower ↔ block) := by
  dsimp only
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have all_to_single (h : numericalRadius A = ‖A‖ ∧
      ∀ m : ℕ, 0 < m → numericalRadius (schurPower A m) = numericalRadius A ^ m) :
      numericalRadius (schurPower A m₀) = ‖A‖ ^ m₀ := by
    rw [h.2 m₀ (by omega), h.1]
  have zero_all (h : A = 0) : numericalRadius A = ‖A‖ ∧
      ∀ m : ℕ, 0 < m → numericalRadius (schurPower A m) = numericalRadius A ^ m := by
    subst A
    have hz : numericalRadius (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      obtain ⟨x, _, hx, _⟩ := attained (0 : Matrix (Fin n) (Fin n) ℂ)
      rw [← hx]
      simp [quadratic]
    refine ⟨by simp [hz], fun m hm ↦ ?_⟩
    have hp : schurPower (0 : Matrix (Fin n) (Fin n) ℂ) m = 0 := by
      ext
      simp [schurPower, Nat.ne_of_gt hm]
    simp [hp, hz, Nat.ne_of_gt hm]
  by_cases hzero : A = 0
  · exact ⟨⟨all_to_single, fun _ ↦ zero_all hzero⟩,
      ⟨fun _ ↦ Or.inl hzero, fun _ ↦ all_to_single (zero_all hzero)⟩⟩
  let s : ℂ := (‖A‖ : ℂ)
  let M := s⁻¹ • A
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hzero
  have hs : s ≠ 0 := by simpa [s] using hpos.ne'
  have hM : ‖M‖ = 1 := by simp [M, s, norm_smul, hpos.ne']
  have hA : A = s • M := by simp [M, smul_smul, hs]
  have hpow (m : ℕ) :
      numericalRadius (schurPower A m) = ‖A‖ ^ m * numericalRadius (schurPower M m) := by
    conv_lhs => rw [hA]
    rw [power_smul, radius_smul, norm_pow]
    simp [s]
  have hblocks : HasWeightedBlock A ‖A‖ ↔ HasWeightedBlock M 1 := by
    constructor <;> rintro ⟨k, hk, hkn, q, σ, d, B, hd, hB, hq⟩
    · refine ⟨k, hk, hkn, q, σ, d, B, hd, hB, ?_⟩
      rw [coordinate_similarity] at hq ⊢
      change s⁻¹ • A.submatrix q q = _
      rw [hq, ← show s = (‖A‖ : ℂ) from rfl, smul_smul, inv_mul_cancel₀ hs]
      simp
    · refine ⟨k, hk, hkn, q, σ, d, B, hd, hB, ?_⟩
      rw [coordinate_similarity] at hq ⊢
      conv_lhs => rw [hA]
      change s • M.submatrix q q = _
      simp [hq, s]
  have single_to_block (h : numericalRadius (schurPower A m₀) = ‖A‖ ^ m₀) :
      A = 0 ∨ HasWeightedBlock A ‖A‖ := by
    rw [hpow] at h
    have hr : numericalRadius (schurPower M m₀) = 1 :=
      (mul_eq_left₀ (pow_pos hpos m₀).ne').mp h
    exact Or.inr (hblocks.mpr (block_of_radius M hM.le (by omega) hr))
  have block_to_all (h : A = 0 ∨ HasWeightedBlock A ‖A‖) : numericalRadius A = ‖A‖ ∧
      ∀ m : ℕ, 0 < m → numericalRadius (schurPower A m) = numericalRadius A ^ m := by
    rcases h with ha | ha
    · exact zero_all ha
    have hp (m : ℕ) (hm : 0 < m) := radius_of_block M hM (hblocks.mp ha) hm
    have hp1 : schurPower A 1 = A := by ext; simp [schurPower]
    have hr : numericalRadius A = ‖A‖ := by simpa [hp1, hp 1 (by omega)] using hpow 1
    exact ⟨hr, fun m hm ↦ by rw [hpow, hp m hm, mul_one, hr]⟩
  exact ⟨⟨all_to_single, block_to_all ∘ single_to_block⟩,
    ⟨single_to_block, all_to_single ∘ block_to_all⟩⟩

private theorem radius_ge_one_of_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) {v : ι → ℂ} (h : A *ᵥ v = v) (hv : v ≠ 0) :
    1 ≤ numericalRadius A := by
  let x : EuclideanSpace ℂ ι := toLp 2 v
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun he ↦ hv (congrArg WithLp.ofLp he)
  let y : EuclideanSpace ℂ ι := (↑‖x‖⁻¹ : ℂ) • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hx.ne']
  have he : (operator A) y = (1 : ℂ) • y := by
    simp [y, x, h]
  obtain ⟨_, _, _, hmax⟩ := attained A
  simpa [quadratic_of_eigenvector A y hy he] using hmax y hy

/-- The second power test can hold together with the norm equality while the cubic test fails. -/
theorem exponent_two_sharp :
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(3 : ℂ) / 5, 4 / 5; 4 / 5, -(3 / 5)]
    ‖H‖ = 1 ∧ numericalRadius H = 1 ∧ numericalRadius (schurPower H 2) = 1 ∧
      numericalRadius (schurPower H 3) < 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(3 : ℂ) / 5, 4 / 5; 4 / 5, -(3 / 5)]
  change ‖H‖ = 1 ∧ numericalRadius H = 1 ∧ numericalRadius (schurPower H 2) = 1 ∧
    numericalRadius (schurPower H 3) < 1
  have hmul : Hᴴ * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.conj_ofNat]
  have hn : ‖H‖ = 1 := by
    have he : ‖Hᴴ * H‖ = ‖H‖ * ‖H‖ := l2_opNorm_conjTranspose_mul_self H
    rw [hmul, norm_one] at he
    nlinarith [norm_nonneg H]
  have fixed1 : H *ᵥ ![(2 : ℂ), 1] = ![2, 1] := by
    ext i
    fin_cases i <;> norm_num [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fixed2 : schurPower H 2 *ᵥ ![(1 : ℂ), 1] = ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [H, schurPower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ne1 : ![(2 : ℂ), 1] ≠ 0 := fun h ↦ by
    have he := congrFun h 0
    norm_num at he
  have ne2 : ![(1 : ℂ), 1] ≠ 0 := fun h ↦ by
    have he := congrFun h 0
    norm_num at he
  refine ⟨hn, le_antisymm ((radius_le_norm H).trans hn.le)
    (radius_ge_one_of_fixed H fixed1 ne1), le_antisymm (radius_power_le H hn.le 2 (by decide))
    (radius_ge_one_of_fixed (schurPower H 2) fixed2 ne2), ?_⟩
  apply lt_of_le_of_ne (radius_power_le H hn.le 3 (by decide))
  intro h
  obtain ⟨k, hk, _, q, σ, d, B, hd, _, he⟩ := block_of_radius H hn.le (by decide) h
  rw [coordinate_similarity] at he
  let i : Fin k := ⟨0, hk⟩
  have hc := congrFun (congrFun he (Sum.inl i)) (Sum.inl (σ i))
  change H (q (.inl i)) (q (.inl (σ i))) =
    (1 : ℂ) * (diagonal d * σ.permMatrix ℂ) i (σ i) at hc
  have hl (a b : Fin 2) : ‖H a b‖ < 1 := by
    fin_cases a <;> fin_cases b <;> norm_num [H, norm_div]
  have hz := hl (q (.inl i)) (q (.inl (σ i)))
  rw [hc, one_mul] at hz
  simp [hd] at hz

end OmegaMath.BhuniaSchurRadius
