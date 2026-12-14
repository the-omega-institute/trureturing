/- GID: D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Kraus support, Gram saturation and continuation of purity identities. -/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.OneCopyReadout

namespace KrausAction
open scoped Matrix BigOperators ComplexConjugate

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

def columnMass (A : K → Matrix I I ℂ) (r j : I) : ℝ :=
  ∑ k, Complex.normSq (A k r j)

def image (A : K → Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, A k * X * (A k)ᴴ

/-- Each output diagonal is a nonnegative linear combination of the input
diagonal entries, with coefficients given by the squared Kraus columns. -/
theorem diagonal_image (A : K → Matrix I I ℂ) (x : I → ℝ) (r : I) :
    image A (Matrix.diagonal fun j => (x j : ℂ)) r r =
      ↑(∑ j, columnMass A r j * x j) := by
  have component (k : K) :
      (A k * Matrix.diagonal (fun j => (x j : ℂ)) * (A k)ᴴ) r r =
        ∑ j, ((Complex.normSq (A k r j) * x j : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    change A k r j * (x j : ℂ) * conj (A k r j) = _
    rw [mul_right_comm, Complex.mul_conj, Complex.ofReal_mul]
  simp only [image, Matrix.sum_apply, component, columnMass,
    Finset.sum_mul, Complex.ofReal_sum]
  exact Finset.sum_comm

/-- A zero coefficient forces every Kraus operator to vanish at that entry. -/
theorem zero_columnMass_forces_zero (A : K → Matrix I I ℂ) {r j : I}
    (zero : columnMass A r j = 0) (k : K) : A k r j = 0 := by
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    Complex.normSq_nonneg (A k r j))).mp zero k (Finset.mem_univ k)

/-- When the Kraus supports follow one permutation, each reindexed matrix slot
is multiplied by precisely the inner product of the associated Kraus columns. -/
theorem image_at_permutation (A : K → Matrix I I ℂ) (p : Equiv.Perm I)
    (support : ∀ k r j, p j ≠ r → A k r j = 0) (X : Matrix I I ℂ) (i j : I) :
    image A X (p i) (p j) =
      (∑ k, A k (p i) i * conj (A k (p j) j)) * X i j := by
  simp only [image, Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have left_entry :
      (A k * X) (p i) j = A k (p i) i * X i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro t _ h
      rw [support k (p i) t (fun eq => h (p.injective eq)), zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [left_entry, Matrix.conjTranspose_apply]
    change A k (p i) i * X i j * conj (A k (p j) j) = _
    ring
  · intro t _ h
    rw [Matrix.conjTranspose_apply, support k (p j) t (fun eq => h (p.injective eq)),
      star_zero, mul_zero]
  · simp

private def phasedPermutation (p : Equiv.Perm I) (phase : I → ℂ) : Matrix I I ℂ :=
  fun r j => if r = p j then phase j else 0

private theorem phasedPermutation_unitary (p : Equiv.Perm I) (phase : I → ℂ)
    (unit_phase : ∀ j, ‖phase j‖ = 1) :
    phasedPermutation p phase ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (p i)]
  · simp only [Matrix.conjTranspose_apply]
    by_cases same : i = j
    · subst j
      simp only [phasedPermutation, ite_true, Matrix.one_apply_eq]
      change conj (phase i) * phase i = 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit_phase i]
      norm_num
    · have different : p i ≠ p j := fun h => same (p.injective h)
      simp [phasedPermutation, same, different]
  · intro k _ hk
    simp [phasedPermutation, Matrix.conjTranspose_apply, hk]
  · simp

/-- If all columns are phase copies of one reference amplitude, every
Kraus operator is a scalar multiple of the same monomial unitary. -/
theorem common_phase_conjugation (A : K → Matrix I I ℂ) (p : Equiv.Perm I)
    (support : ∀ k r j, p j ≠ r → A k r j = 0)
    (phase : I → ℂ) (unit_phase : ∀ j, ‖phase j‖ = 1)
    (scale : K → ℂ) (factors : ∀ k j, A k (p j) j = scale k * phase j) :
    ∃ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ ∧
      (∀ r j, r ≠ p j → U r j = 0) ∧
      ∀ X : Matrix I I ℂ, image A X =
        ((∑ k, Complex.normSq (scale k) : ℝ) : ℂ) • (U * X * Uᴴ) := by
  let U := phasedPermutation p phase
  refine ⟨U, phasedPermutation_unitary p phase unit_phase,
    fun r j neq => by simp [U, phasedPermutation, neq], ?_⟩
  have all_factors (k : K) : A k = scale k • U := by
    ext r j
    by_cases equal : r = p j
    · subst r
      simp [U, phasedPermutation, factors]
    · simp [U, phasedPermutation, equal, support k r j (Ne.symm equal)]
  intro X
  simp only [image, all_factors, Matrix.smul_mul, Matrix.conjTranspose_smul,
    Matrix.mul_smul, smul_smul]
  rw [Complex.ofReal_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  change (conj (scale k) * scale k) • (U * X * Uᴴ) =
    (Complex.normSq (scale k) : ℂ) • (U * X * Uᴴ)
  rw [mul_comm, Complex.mul_conj]

end KrausAction

namespace KrausColumns

open scoped InnerProductSpace

variable {I K : Type*} [Fintype K]

/-- A nonzero family of equal-length Kraus columns that saturates the Cauchy–Schwarz bound
with the reference column differs from one column only by complex phases. -/
theorem common_column_up_to_phase
    (A : I → EuclideanSpace ℂ K) (reference : I) (r : ℝ) (positive : 0 < r)
    (same_norm : ∀ i, ‖A i‖ = r)
    (saturated : ∀ i, ‖⟪A reference, A i⟫_ℂ‖ = r^2) :
    ∃ p : I → ℂ, (∀ i, ‖p i‖ = 1) ∧ (∀ i, A i = p i • A reference) := by
  classical
  have nonzero (i : I) : A i ≠ 0 := by
    intro h
    have eq := same_norm i
    rw [h, norm_zero] at eq
    exact positive.ne' eq.symm
  have scalar (i : I) : ∃ p : ℂ, ‖p‖ = 1 ∧ A i = p • A reference := by
    have eq : ‖⟪A reference, A i⟫_ℂ‖ = ‖A reference‖ * ‖A i‖ := by
      rw [saturated, same_norm, same_norm, pow_two]
    obtain ⟨z, _, hz⟩ := (norm_inner_eq_norm_iff (nonzero reference) (nonzero i)).mp eq
    refine ⟨z, ?_, hz⟩
    have norms := congrArg norm hz
    rw [norm_smul, same_norm, same_norm] at norms
    exact mul_right_cancel₀ positive.ne' (norms.symm.trans (one_mul _).symm)
  choose phase hnorm hphase using scalar
  exact ⟨phase, hnorm, hphase⟩

open scoped BigOperators ComplexConjugate

/-- If the diagonal and the reference column of the Gram matrix have a common modulus,
every column is a phase multiple of the reference column. -/
theorem entry_phases_of_gram (A : I → K → ℂ) (ref : I)
    (c : ℝ) (diagonal : ∀ i, Complex.normSq (∑ k, A i k * conj (A i k)) = c)
    (reference : ∀ i, Complex.normSq (∑ k, A i k * conj (A ref k)) = c) :
    ∃ phase : I → ℂ, (∀ i, ‖phase i‖ = 1) ∧ (∀ i k, A i k = A ref k * phase i) := by
  let V (i : I) : EuclideanSpace ℂ K := WithLp.toLp 2 (A i)
  have diag (i : I) :
      (∑ k, A i k * conj (A i k)) = ((‖V i‖^2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have degree_four (i : I) : ‖V i‖^4 = c := by
    have g := diagonal i
    rw [diag, Complex.normSq_ofReal] at g
    calc
      ‖V i‖^4 = ‖V i‖^2 * ‖V i‖^2 := by ring
      _ = c := g
  have same_norm (i : I) : ‖V i‖ = ‖V ref‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp
      ((degree_four i).trans (degree_four ref).symm)
  by_cases hz : V ref = 0
  · have hzero (i : I) (k : K) : A i k = 0 := by
      have hv : V i = 0 := norm_eq_zero.mp ((same_norm i).trans (by simp [hz]))
      simpa [V] using congrArg (fun x : EuclideanSpace ℂ K => x k) hv
    exact ⟨fun _ => 1, fun _ => norm_one, fun i k => by simp [hzero]⟩
  have hRef : 0 < ‖V ref‖ := norm_pos_iff.mpr hz
  have cross (i : I) : ‖⟪V ref, V i⟫_ℂ‖ = ‖V ref‖^2 := by
    have square : ‖⟪V ref, V i⟫_ℂ‖^2 = c := by
      rw [Complex.sq_norm, PiLp.inner_apply]
      simpa [V, RCLike.inner_apply] using reference i
    refine (pow_left_inj₀ (norm_nonneg _) (sq_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp ?_
    rw [square, show (‖V ref‖^2)^2 = ‖V ref‖^4 by ring, degree_four ref]
  obtain ⟨phase, unit, factored⟩ := common_column_up_to_phase V ref ‖V ref‖ hRef same_norm cross
  refine ⟨phase, unit, fun i k => ?_⟩
  have component := congrArg (fun V : EuclideanSpace ℂ K => V k) (factored i)
  simpa [V, smul_eq_mul, mul_comm] using component

end KrausColumns


namespace GramPurity
open scoped Matrix BigOperators ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

def measured (a : I → I → ℝ) (X : Matrix I I ℂ) : ℝ :=
  ∑ ij : I × I, a ij.1 ij.2 * Complex.normSq (X ij.1 ij.2)

private theorem measured_single (a : I → I → ℝ) (i j : I) :
    measured a (Matrix.single i j 1) = a i j := by
  have squared (ij : I × I) :
      Complex.normSq ((Matrix.single i j 1 : Matrix I I ℂ) ij.1 ij.2) =
        if (i,j) = ij then 1 else 0 := by
    obtain ⟨u,v⟩ := ij
    simp only [Matrix.single_apply, Prod.mk.injEq]
    split <;> simp
  simp [measured, squared, mul_ite]

private theorem measured_pair (a : I → I → ℝ) {i j : I} (different : i ≠ j) :
    measured a (Matrix.single i j 1 + Matrix.single j i 1) = a i j + a j i := by
  have squared (ij : I × I) :
      Complex.normSq ((Matrix.single i j 1 + Matrix.single j i 1 : Matrix I I ℂ) ij.1 ij.2) =
        (if (i,j) = ij then 1 else 0) + (if (j,i) = ij then 1 else 0) := by
    obtain ⟨u,v⟩ := ij
    simp only [Matrix.add_apply, Matrix.single_apply, Prod.mk.injEq]
    by_cases forward : i = u ∧ j = v <;> by_cases backward : j = u ∧ i = v
    · exact (different (forward.1.trans backward.1.symm)).elim
    · simp only [ite_eq_left forward, ite_eq_right backward, add_zero, Complex.normSq_one]
    · simp only [ite_eq_right forward, ite_eq_left backward, zero_add, Complex.normSq_one]
    · simp only [ite_eq_right forward, ite_eq_right backward, add_zero, Complex.normSq_zero]
  simp only [measured, squared, mul_add, mul_ite, Finset.sum_add_distrib]
  simp

/-- Testing the diagonal and conjugate pairs determines every symmetric coefficient
of a squared-modulus form. -/
theorem weighted_purity_eq_on_hermitian (a : I → I → ℝ) (c : ℝ)
    (symm : ∀ i j, a i j = a j i)
    (law : ∀ X : Matrix I I ℂ, X.IsHermitian → measured a X = c * measured (fun _ _ => 1) X) :
    ∀ i j, a i j = c := by
  intro i j
  by_cases same : i = j
  · subst j
    have hermitian : (Matrix.single i i (1 : ℂ)).IsHermitian := by
      change (Matrix.single i i (1 : ℂ))ᴴ = _
      simp [Matrix.conjTranspose_single]
    simpa [measured_single] using law (Matrix.single i i 1) hermitian
  · let X : Matrix I I ℂ := Matrix.single i j 1 + Matrix.single j i 1
    have hermitian : X.IsHermitian := by
      change Xᴴ = X
      simp [X, Matrix.conjTranspose_add, Matrix.conjTranspose_single, add_comm]
    have measured_eq := law X hermitian
    change measured a (Matrix.single i j 1 + Matrix.single j i 1) =
      c * measured (fun _ _ => 1) (Matrix.single i j 1 + Matrix.single j i 1) at measured_eq
    rw [measured_pair a same, measured_pair _ same, symm i j] at measured_eq
    linarith [symm i j]

end GramPurity

namespace KrausGram

open KrausAction GramPurity
open scoped BigOperators Matrix ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- Purity scaling on all Hermitian inputs saturates every reindexed Gram
coefficient of the Kraus branch. -/
theorem equal_gram_norm_squares (A : K → Matrix I I ℂ) (p : Equiv.Perm I)
    (support : ∀ k r j, p j ≠ r → A k r j = 0) (c : ℝ)
    (scale : ∀ X : Matrix I I ℂ, X.IsHermitian →
      measured (fun _ _ => 1) (image A X) = c * measured (fun _ _ => 1) X) :
    ∀ i j, Complex.normSq (∑ k, A k (p i) i * conj (A k (p j) j)) = c := by
  let G (i j : I) : ℂ := ∑ k, A k (p i) i * conj (A k (p j) j)
  have reindex (Y : Matrix I I ℂ) :
      measured (fun _ _ => 1) Y = ∑ i, ∑ j, Complex.normSq (Y (p i) (p j)) := by
    simp only [measured, Fintype.sum_prod_type, one_mul]
    calc
      _ = ∑ i, ∑ j, Complex.normSq (Y (p i) j) :=
        (Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (Y i j))).symm
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (Equiv.sum_comp p (fun j => Complex.normSq (Y (p i) j))).symm
  have gram_conj (i j : I) : conj (G i j) = G j i := by
    simp [G, map_sum, map_mul, mul_comm]
  have norm_symmetric (i j : I) : Complex.normSq (G i j) = Complex.normSq (G j i) := by
    rw [← gram_conj i j, Complex.normSq_conj]
  have weighted (X : Matrix I I ℂ) (hermitian : X.IsHermitian) :
      measured (fun i j => Complex.normSq (G i j)) X = c * measured (fun _ _ => 1) X := by
    calc
      _ = measured (fun _ _ => 1) (image A X) := by
        rw [reindex]
        simp only [measured, Fintype.sum_prod_type, image_at_permutation A p support, G, map_mul]
      _ = _ := scale X hermitian
  exact weighted_purity_eq_on_hermitian (fun i j => Complex.normSq (G i j)) c norm_symmetric weighted

end KrausGram


namespace PurityPolynomial

open Polynomial

private theorem quadratic_irreducible (P : ℝ[X]) (degree_two : P.natDegree = 2)
    (positive : ∀ t, 0 < P.eval t) : Irreducible P := by
  have nonzero : P ≠ 0 := by
    intro h
    simpa [h] using positive 0
  have nonunit : ¬ IsUnit P := by
    intro h
    have degree_zero := natDegree_eq_zero_of_isUnit h
    omega
  apply (irreducible_iff_lt_natDegree_lt nonzero nonunit).2
  intro Q monic smaller divides
  rw [degree_two] at smaller
  have degree_one : Q.natDegree = 1 := by
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp smaller
    omega
  have Qdegree : Q.degree = 1 := by
    rw [degree_eq_natDegree monic.ne_zero, degree_one]
    rfl
  obtain ⟨t, ht⟩ := exists_root_of_degree_eq_one Qdegree
  have root : P.eval t = 0 := (IsRoot.dvd ht divides)
  exact (ne_of_gt (positive t)) root

private theorem divides_of_degree_at_most_two {P Q : ℝ[X]}
    (degree_two : P.natDegree = 2) (degree_limit : Q.natDegree ≤ 2) (divides : P ∣ Q) :
    ∃ c : ℝ, Q = P * C c := by
  by_cases h : Q = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨R, eq⟩ := divides
  have Pnz : P ≠ 0 := by
    intro zero
    simp [zero] at degree_two
  have Rnz : R ≠ 0 := by
    intro zero
    exact h (by simp [eq, zero])
  have degree_R : R.natDegree = 0 := by
    rw [eq, natDegree_mul Pnz Rnz, degree_two] at degree_limit
    omega
  exact ⟨R.coeff 0, eq.trans (congrArg (P * ·) (eq_C_of_natDegree_eq_zero degree_R))⟩

/-- On a plane with positive input purity, a slot polynomial that is not divisible
by the input purity polynomial forces the output purity to be proportional. -/
theorem purity_proportional_on_plane (P V W B : ℝ[X])
    (degree_two : P.natDegree = 2) (positive : ∀ t, 0 < P.eval t)
    (output_degree : V.natDegree ≤ 2) (varies : ¬ P ∣ B)
    (readout : P * W = V * B) : ∃ c : ℝ, V = P * C c := by
  have product : P ∣ V * B := by rw [← readout]; exact dvd_mul_right _ _
  have output := ((quadratic_irreducible P degree_two positive).prime.dvd_mul.mp product).resolve_right varies
  exact divides_of_degree_at_most_two degree_two output_degree output

open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I]

private def weightLine (u v : ℂ) : ℝ[X] :=
  C (Complex.normSq u) + C (2 * (u.re * v.re + u.im * v.im)) * X +
    C (Complex.normSq v) * X ^ 2

private theorem weightLine_eval (u v : ℂ) (t : ℝ) :
    (weightLine u v).eval t = Complex.normSq (u + (t : ℂ) * v) := by
  simp [weightLine, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem weightLine_coeff_zero (u v : ℂ) :
    (weightLine u v).coeff 0 = Complex.normSq u := by
  simp [weightLine, coeff_X_pow]

private theorem weightLine_coeff_two (u v : ℂ) :
    (weightLine u v).coeff 2 = Complex.normSq v := by
  simp [weightLine, coeff_C_mul, coeff_X_pow]

private theorem weightLine_degree (u v : ℂ) : (weightLine u v).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  simp only [weightLine, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [h0, Ne.symm h1, h2]

def matrixPurity (A : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

theorem matrixPurity_pos {A : Matrix I I ℂ} (hA : A ≠ 0) :
    0 < matrixPurity A := by
  classical
  have h : ¬ ∀ i j, A i j = 0 := by
    intro h
    apply hA
    ext i j
    simpa using h i j
  push Not at h
  obtain ⟨i, j, h⟩ := h
  have hweight : 0 < Complex.normSq (A i j) := by
    refine lt_of_le_of_ne (Complex.normSq_nonneg _) ?_
    exact fun hz => h (Complex.normSq_eq_zero.mp hz.symm)
  apply hweight.trans_le
  exact (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A i k))
        (Finset.mem_univ j)).trans
    (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg (A k l))
      (Finset.mem_univ i))

private def purityLine (A B : Matrix I I ℂ) : ℝ[X] :=
  ∑ i, ∑ j, weightLine (A i j) (B i j)

private theorem purityLine_eval (A B : Matrix I I ℂ) (t : ℝ) :
    (purityLine A B).eval t = matrixPurity (A + (t : ℂ) • B) := by
  simp [purityLine, matrixPurity, weightLine_eval, eval_finsetSum]

private theorem purityLine_coeff_zero (A B : Matrix I I ℂ) :
    (purityLine A B).coeff 0 = matrixPurity A := by
  simp [purityLine, matrixPurity, weightLine_coeff_zero, finsetSum_coeff]

private theorem purityLine_coeff_two (A B : Matrix I I ℂ) :
    (purityLine A B).coeff 2 = matrixPurity B := by
  simp [purityLine, matrixPurity, weightLine_coeff_two, finsetSum_coeff]

private theorem purityLine_degree_le (A B : Matrix I I ℂ) : (purityLine A B).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [purityLine, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    natDegree_le_iff_coeff_eq_zero.mp (weightLine_degree _ _) k hk

private theorem purityLine_degree (A B : Matrix I I ℂ) (hB : B ≠ 0) :
    (purityLine A B).natDegree = 2 := by
  apply le_antisymm (purityLine_degree_le A B)
  apply le_natDegree_of_ne_zero
  rw [purityLine_coeff_two]
  exact (matrixPurity_pos hB).ne'

private def classLine (K : I → I → ℝ) (A B : Matrix I I ℂ) : ℝ[X] :=
  ∑ i, ∑ j, C (K i j) * weightLine (A i j) (B i j)

private theorem classLine_eval (K : I → I → ℝ) (A B : Matrix I I ℂ) (t : ℝ) :
    (classLine K A B).eval t =
      ∑ i, ∑ j, K i j * Complex.normSq ((A + (t : ℂ) • B) i j) := by
  simp [classLine, weightLine_eval, eval_finsetSum]

private theorem classLine_coeff_zero (K : I → I → ℝ) (A B : Matrix I I ℂ) :
    (classLine K A B).coeff 0 = ∑ i, ∑ j, K i j * Complex.normSq (A i j) := by
  simp [classLine, finsetSum_coeff, weightLine_coeff_zero]

private theorem classLine_coeff_two (K : I → I → ℝ) (A B : Matrix I I ℂ) :
    (classLine K A B).coeff 2 = ∑ i, ∑ j, K i j * Complex.normSq (B i j) := by
  simp [classLine, finsetSum_coeff, weightLine_coeff_two, coeff_C_mul]

private theorem classLine_degree_le (K : I → I → ℝ) (A B : Matrix I I ℂ) :
    (classLine K A B).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [classLine, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [natDegree_le_iff_coeff_eq_zero.mp (weightLine_degree _ _) k hk, mul_zero]

def slotWeight (K : I → I → ℝ) (A : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, K i j * Complex.normSq (A i j)

private theorem slotWeight_smul (K : I → I → ℝ) (a : ℂ) (A : Matrix I I ℂ) :
    slotWeight K (a • A) = Complex.normSq a * slotWeight K A := by
  simp only [slotWeight, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrixPurity_smul (a : ℂ) (A : Matrix I I ℂ) :
    matrixPurity (a • A) = Complex.normSq a * matrixPurity A := by
  simpa [slotWeight, matrixPurity] using slotWeight_smul (fun _ _ => 1) a A

private theorem endpoint_distinction_implies_varying (K : I → I → ℝ) {A B : Matrix I I ℂ}
    (varies : slotWeight K A * matrixPurity B ≠ slotWeight K B * matrixPurity A) :
    ¬ purityLine A B ∣ classLine K A B := by
  have hB : B ≠ 0 := by
    rintro rfl
    simp [slotWeight, matrixPurity] at varies
  intro h
  obtain ⟨c, hc⟩ := divides_of_degree_at_most_two
    (purityLine_degree A B hB) (classLine_degree_le K A B) h
  have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) hc
  have h2 := congrArg (fun q : ℝ[X] => q.coeff 2) hc
  simp only [classLine_coeff_zero,classLine_coeff_two,coeff_mul_C,
    purityLine_coeff_zero,purityLine_coeff_two] at h0 h2
  apply varies
  unfold slotWeight
  rw [h0,h2]
  ring

private theorem varying_slot_independent (K : I → I → ℝ) {A B : Matrix I I ℂ}
    (varies : ¬ purityLine A B ∣ classLine K A B) :
    B ≠ 0 ∧ ∀ t : ℝ, A + (t : ℂ) • B ≠ 0 := by
  have hB : B ≠ 0 := by
    rintro rfl
    apply varies
    by_cases hA : A = 0
    · subst A
      simp only [purityLine, classLine, weightLine, Matrix.zero_apply, map_zero,
        Complex.zero_im, Complex.zero_re, zero_mul, add_zero, mul_zero, Finset.sum_const_zero]
      exact dvd_rfl
    · refine ⟨C (slotWeight K A / matrixPurity A),?_⟩
      apply Polynomial.funext
      intro x
      simp only [eval_mul,eval_C,purityLine_eval,classLine_eval,smul_zero,add_zero,slotWeight]
      exact (mul_div_cancel₀ _ (matrixPurity_pos hA).ne').symm
  refine ⟨hB,fun t hz => ?_⟩
  have hA : A = (-(t : ℂ)) • B := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
  apply varies
  refine ⟨C (slotWeight K B / matrixPurity B),?_⟩
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_C,purityLine_eval,classLine_eval]
  change slotWeight K (A + (x : ℂ) • B) =
    matrixPurity (A + (x : ℂ) • B) * (slotWeight K B / matrixPurity B)
  rw [hA,← add_smul,slotWeight_smul,matrixPurity_smul]
  field_simp [(matrixPurity_pos hB).ne']

/-- A varying slot in an exact line of the readout identity forces one purity multiplier
on the real span of the two input matrices. -/
theorem proportional_purity_for_varying_slot
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (K : I → I → ℝ)
    (A B : Matrix I I ℂ) (i j : I)
    (varies : ¬ purityLine A B ∣ classLine K A B)
    (readout : ∀ X : Matrix I I ℂ, X ∈ Set.range (fun t : ℝ => A + (t : ℂ) • B) →
      matrixPurity X * Complex.normSq (F X i j) = matrixPurity (F X) * slotWeight K X) :
    ∃ c : ℝ, ∀ s t : ℝ,
      matrixPurity (F ((s : ℂ) • A + (t : ℂ) • B)) =
        c * matrixPurity ((s : ℂ) • A + (t : ℂ) • B) := by
  obtain ⟨hB,indep⟩ := varying_slot_independent K varies
  have poly :
      purityLine A B * weightLine (F A i j) (F B i j) =
        purityLine (F A) (F B) * classLine K A B := by
    apply Polynomial.eq_of_infinite_eval_eq
    convert Set.infinite_univ (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, eval_mul, purityLine_eval,
      weightLine_eval, classLine_eval]
    simpa [map_add, map_smul, slotWeight] using readout (A + (t : ℂ) • B) ⟨t, rfl⟩
  obtain ⟨c, hc⟩ := purity_proportional_on_plane _ _ _ _
      (purityLine_degree A B hB)
      (fun t => by rw [purityLine_eval]; exact matrixPurity_pos (indep t))
      (purityLine_degree_le _ _) varies poly
  refine ⟨c, fun s t => ?_⟩
  by_cases hs : s = 0
  · have at_B := congrArg (fun p : ℝ[X] => p.coeff 2) hc
    simp only [coeff_mul_C, purityLine_coeff_two] at at_B
    simp only [hs, Complex.ofReal_zero, zero_smul, zero_add, map_smul, matrixPurity_smul, at_B]
    ring
  · have line (r : ℝ) : matrixPurity (F (A + (r : ℂ) • B)) =
        c * matrixPurity (A + (r : ℂ) • B) := by
      simpa [eval_mul, purityLine_eval, map_add, map_smul, mul_comm] using congrArg (fun p : ℝ[X] => p.eval r) hc
    have split : (s : ℂ) • A + (t : ℂ) • B = (s : ℂ) • (A + ((t/s : ℝ) : ℂ) • B) := by
      rw [smul_add, smul_smul, ← Complex.ofReal_mul, show s * (t/s) = t by field_simp]
    rw [split, map_smul, matrixPurity_smul, matrixPurity_smul, line]
    ring

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem positive_translate [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (hermitian : A.IsHermitian) {t : ℝ} (large : ‖A‖ < t) :
    (A + (t : ℂ) • (1 : Matrix I I ℂ)).PosDef := by
  have selfAdjoint : IsSelfAdjoint A := hermitian
  have nonnegative : 0 ≤ A + algebraMap ℝ (Matrix I I ℂ) ‖A‖ := by
    have bound := IsSelfAdjoint.neg_algebraMap_norm_le_self A selfAdjoint
    rw [neg_le_iff_add_nonneg] at bound
    simpa [add_comm] using bound
  have positive : IsStrictlyPositive (algebraMap ℝ (Matrix I I ℂ) (t - ‖A‖)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact IsStrictlyPositive.smul (sub_pos.mpr large) isStrictlyPositive_one
  have combined := IsStrictlyPositive.nonneg_add nonnegative positive
  rw [add_assoc, ← map_add, show ‖A‖ + (t - ‖A‖) = t by ring] at combined
  have same : algebraMap ℝ (Matrix I I ℂ) t = (t : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.algebraMap_matrix_apply, hij]
  rw [same] at combined
  exact Matrix.isStrictlyPositive_iff_posDef.mp combined

/-- Clearing the two purity denominators gives a fourth-degree identity.
A positive-definite translate of each Hermitian input lies on an entire ray. -/
theorem cross_readout_on_hermitian [DecidableEq I] [Nonempty I]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (K : I → I → ℝ)
    (i j : I)
    (readout : ∀ X : Matrix I I ℂ, X.PosDef →
      matrixPurity X * Complex.normSq (F X i j) =
        matrixPurity (F X) * ∑ k, ∑ l, K k l * Complex.normSq (X k l))
    (A : Matrix I I ℂ) (hermitian : A.IsHermitian) :
    matrixPurity A * Complex.normSq (F A i j) =
      matrixPurity (F A) * ∑ k, ∑ l, K k l * Complex.normSq (A k l) := by
  have poly :
      purityLine A 1 * weightLine (F A i j) (F 1 i j) =
        purityLine (F A) (F 1) * classLine K A 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite ‖A‖).mono
    intro t ht
    simp only [Set.mem_ofPred_eq, eval_mul, purityLine_eval, weightLine_eval, classLine_eval]
    simpa [map_add, map_smul] using readout (A + (t : ℂ) • 1) (positive_translate hermitian ht)
  have at_zero := congrArg (fun p : ℝ[X] => p.eval 0) poly
  simpa [purityLine_eval, weightLine_eval, classLine_eval] using at_zero


/-- The cleared ordered-slot identity extends from density inputs to all
Hermitian matrices by homogeneity and positive-definite translation. -/
theorem cross_readout_from_density [DecidableEq I] [Nonempty I]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (K : I → I → ℝ) (i j : I)
    (readout : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 →
      matrixPurity X * Complex.normSq (F X i j) = matrixPurity (F X) * slotWeight K X)
    (A : Matrix I I ℂ) (hermitian : A.IsHermitian) :
    matrixPurity A * Complex.normSq (F A i j) = matrixPurity (F A) * slotWeight K A := by
  apply cross_readout_on_hermitian F K i j _ A hermitian
  intro X pos
  have tr_pos : 0 < X.trace := pos.trace_pos
  have tr_nz := tr_pos.ne'
  have tr_real : X.trace = (X.trace.re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using tr_pos.le)
  let B := X.trace⁻¹ • X
  have positive_B : B.PosSemidef := by
    dsimp [B]
    apply pos.posSemidef.smul
    rw [← (congrArg Inv.inv tr_real.symm), ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Complex.le_def.mp tr_pos.le).1)
  have unit_trace_B : B.trace = 1 := by
    dsimp [B]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ tr_nz]
  have unscaled : X = X.trace • B := by
    dsimp [B]
    rw [smul_smul, mul_inv_cancel₀ tr_nz, one_smul]
  have h := readout B positive_B unit_trace_B
  change matrixPurity X * Complex.normSq (F X i j) =
    matrixPurity (F X) * slotWeight K X
  rw [show F X = F (X.trace • B) from congrArg F unscaled]
  conv_lhs => rw [show matrixPurity X = matrixPurity (X.trace • B) from congrArg matrixPurity unscaled]
  rw [show slotWeight K X = slotWeight K (X.trace • B) from congrArg (slotWeight K) unscaled]
  simp only [map_smul, matrixPurity_smul, slotWeight_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
  calc
    _ = Complex.normSq X.trace ^ 2 * (matrixPurity B * Complex.normSq (F B i j)) := by ring
    _ = _ := by rw [h]; ring

def slotRatio (K : I → I → ℝ) (A : Matrix I I ℂ) : ℝ :=
  slotWeight K A / matrixPurity A

private def purityRatio (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (A : Matrix I I ℂ) : ℝ :=
  matrixPurity (F A) / matrixPurity A

/-- If a single stochastic output slot takes two distinct values on Hermitian inputs, the
linear map scales the squared Frobenius norm by one scalar on the whole Hermitian space. -/
theorem uniform_purity_from_nonconstant_slot
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (K : I → I → ℝ) (i j : I)
    (readout : ∀ X : Matrix I I ℂ, X.IsHermitian →
      matrixPurity X * Complex.normSq (F X i j) =
        matrixPurity (F X) * slotWeight K X)
    {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (nzA : A ≠ 0) (nzB : B ≠ 0) (varies : slotRatio K A ≠ slotRatio K B) :
    ∃ c : ℝ, ∀ X : Matrix I I ℂ, X.IsHermitian → matrixPurity (F X) = c * matrixPurity X := by
  have connect {X Y : Matrix I I ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (nzX : X ≠ 0) (nzY : Y ≠ 0) (hsep : slotRatio K X ≠ slotRatio K Y) :
      purityRatio F X = purityRatio F Y := by
    have nonzeroX := (matrixPurity_pos nzX).ne'
    have nonzeroY := (matrixPurity_pos nzY).ne'
    have different := fun h => hsep ((div_eq_div_iff nonzeroX nonzeroY).2 h)
    apply (div_eq_div_iff nonzeroX nonzeroY).2
    obtain ⟨c, span⟩ := proportional_purity_for_varying_slot F K X Y i j
      (endpoint_distinction_implies_varying K different) (by
      intro M hM
      obtain ⟨t, rfl⟩ := hM
      apply readout
      exact hX.add (hY.smul (by simp : star (t : ℂ) = (t : ℂ))))
    have h₁ : matrixPurity (F X) = c * matrixPurity X := by simpa using span 1 0
    have h₂ : matrixPurity (F Y) = c * matrixPurity Y := by simpa using span 0 1
    rw [h₁,h₂]
    ring
  refine ⟨purityRatio F A, fun X hX => ?_⟩
  by_cases nzX : X = 0
  · simp [nzX, matrixPurity]
  apply (div_eq_iff (matrixPurity_pos nzX).ne').mp
  by_cases hsep : slotRatio K X = slotRatio K A
  · have other : slotRatio K X ≠ slotRatio K B := hsep.trans_ne varies
    exact (connect hX hB nzX nzB other).trans (connect hA hB nzA nzB varies).symm
  · exact connect hX hA nzX nzA hsep

end

end PurityPolynomial

end D5.S3.Quantum.AURICOmega.OneCopyReadout
