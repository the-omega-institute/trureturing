/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectGramSemantic
   generality: G
   mirror-B: none(waiver:Internal DirectGramSemantic definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
Generic semantic unit for the direct rational Gram certificate.

This draft has not been compiled. It contains complete proof terms, no
postulates, and no dependency on the old SDP, symmetry model, or PPT cone.
The formal repository namespace and registration are left to the integrator.
-/

noncomputable section

open scoped Matrix BigOperators ComplexConjugate

namespace PauliDirectGramDraft

variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
variable [DecidableEq ι]

/-- The ordinary real quadratic form, with a convention matching the JSON. -/
def realQuadratic (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- Entrywise rational-to-real conversion, also usable for rectangular factors. -/
def realMatrix (A : Matrix ι κ ℚ) : Matrix ι κ ℝ :=
  fun i j => (A i j : ℝ)

/-- Real part of the complex Hermitian quadratic form. -/
def complexQuadratic (G : Matrix ι ι ℚ) (v : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (v i) * (G i j : ℂ) * v j).re

theorem realQuadratic_nonneg_of_posSemidef
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : ι → ℝ) :
    0 ≤ realQuadratic A x := by
  simpa [realQuadratic, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using hA.dotProduct_mulVec_nonneg x

theorem realQuadratic_shift (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    realQuadratic (A - r • (1 : Matrix ι ι ℝ)) x =
      realQuadratic A x - r * ∑ i, (x i) ^ 2 := by
  classical
  simp [realQuadratic, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, pow_two, mul_assoc]

/-- A two-coordinate estimate used by the cheap diagonally dominant residual
certificate. It does not invoke a spectral theorem or Gershgorin. -/
theorem weighted_cross_lower_bound (r x y : ℝ) :
    -( |r| * (x ^ 2 + y ^ 2) / 2) ≤ r * x * y := by
  have hplus : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
  have hminus : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    nlinarith [mul_nonneg hr hplus]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    rw [abs_of_nonpos hr']
    nlinarith [mul_nonneg (neg_nonneg.mpr hr') hminus]

/-- A symmetric matrix with diagonal at least `μ` plus its absolute off-row
sum has quadratic form at least `μ * sum x_i^2`.

The residual diagonal is set to zero before the double-sum estimate; hence
the data checks need only one `C` dot product per matrix entry and one
absolute row sum, with no scan through thousands of sparse edge records. -/
theorem realQuadratic_lower_bound_of_diagonal_dominance
    (A : Matrix ι ι ℝ) (μ : ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (hrow : ∀ i, μ + ∑ j, (if i = j then 0 else |A i j|) ≤ A i i)
    (x : ι → ℝ) :
    μ * (∑ i, (x i) ^ 2) ≤ realQuadratic A x := by
  classical
  let O : Matrix ι ι ℝ := fun i j => if i = j then 0 else A i j
  let a : ι → ℝ := fun i => ∑ j, |O i j|
  have hO (i j : ι) : O i j = O j i := by
    by_cases h : i = j
    · subst j
      simp [O]
    · simp [O, h, Ne.symm h, hsymm i j]
  have hrow' (i : ι) : μ + a i ≤ A i i := by
    simpa only [a, O, apply_ite, abs_zero] using hrow i
  have htotal :
      (∑ i, ∑ j, |O i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) =
        ∑ i, a i * (x i) ^ 2 := by
    have hleft :
        (∑ i, ∑ j, |O i j| * (x i) ^ 2) =
          ∑ i, a i * (x i) ^ 2 := by
      simp [a, Finset.sum_mul]
    have hright :
        (∑ i, ∑ j, |O i j| * (x j) ^ 2) =
          ∑ i, a i * (x i) ^ 2 := by
      calc
        _ = ∑ j, ∑ i, |O i j| * (x j) ^ 2 := by rw [Finset.sum_comm]
        _ = ∑ j, ∑ i, |O j i| * (x j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          rw [hO i j]
        _ = _ := hleft
    calc
      _ = ((∑ i, ∑ j, |O i j| * (x i) ^ 2) +
            (∑ i, ∑ j, |O i j| * (x j) ^ 2)) / 2 := by
        simp [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_div]
      _ = ∑ i, a i * (x i) ^ 2 := by rw [hleft, hright]; ring
  have hoff : -(∑ i, a i * (x i) ^ 2) ≤ realQuadratic O x := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
        weighted_cross_lower_bound (O i j) (x i) (x j)
    simpa only [realQuadratic, Finset.sum_neg_distrib, htotal] using h
  have hdiag :
      μ * (∑ i, (x i) ^ 2) + (∑ i, a i * (x i) ^ 2) ≤
        ∑ i, A i i * (x i) ^ 2 := by
    calc
      _ = ∑ i, (μ + a i) * (x i) ^ 2 := by
        simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow' i) (sq_nonneg _)
  have hsplit :
      realQuadratic A x = (∑ i, A i i * (x i) ^ 2) + realQuadratic O x := by
    have hA (i j : ι) : A i j = (if i = j then A i i else 0) + O i j := by
      by_cases h : i = j <;> simp [O, h]
    calc
      _ = ∑ i, ∑ j, ((if i = j then A i i else 0) + O i j) * x i * x j := by
        unfold realQuadratic
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hA i j]
      _ = _ := by
        simp [realQuadratic, add_mul, Finset.sum_add_distrib, pow_two, mul_assoc]
  rw [hsplit]
  linarith

theorem re_conj_rat_mul (r : ℚ) (x y : ℂ) :
    (conj x * (r : ℂ) * y).re =
      (r : ℝ) * (x.re * y.re + x.im * y.im) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ratCast_re, Complex.ratCast_im]
  ring

theorem complexQuadratic_eq_real_imaginary
    (G : Matrix ι ι ℚ) (v : ι → ℂ) :
    complexQuadratic G v =
      realQuadratic (realMatrix G) (fun i => (v i).re) +
        realQuadratic (realMatrix G) (fun i => (v i).im) := by
  calc
    complexQuadratic G v =
        ∑ i, ∑ j, ((G i j : ℝ) * (v i).re * (v j).re +
          (G i j : ℝ) * (v i).im * (v j).im) := by
      simp only [complexQuadratic, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [re_conj_rat_mul]
      ring
    _ = _ := by
      simp only [realQuadratic, realMatrix, Finset.sum_add_distrib]

/-- Diagonal dominance of a rational matrix is enough for the corresponding
bound on arbitrary complex vectors. -/
theorem complexQuadratic_lower_bound_of_diagonal_dominance
    (G : Matrix ι ι ℚ) (μ : ℚ)
    (hsymm : ∀ i j, G i j = G j i)
    (hrow : ∀ i, μ + ∑ j, (if i = j then 0 else |G i j|) ≤ G i i)
    (v : ι → ℂ) :
    (μ : ℝ) * (∑ i, Complex.normSq (v i)) ≤ complexQuadratic G v := by
  have hs : ∀ i j, realMatrix G i j = realMatrix G j i := by
    intro i j
    change (G i j : ℝ) = (G j i : ℝ)
    exact congrArg (fun q : ℚ => (q : ℝ)) (hsymm i j)
  have hr : ∀ i,
      (μ : ℝ) + ∑ j, (if i = j then 0 else |realMatrix G i j|) ≤
        realMatrix G i i := by
    intro i
    have hcast := (Rat.cast_le (K := ℝ)).mpr (hrow i)
    simpa only [Rat.cast_add, Rat.cast_sum, apply_ite, Rat.cast_zero,
      Rat.cast_abs, realMatrix] using hcast
  have hre := realQuadratic_lower_bound_of_diagonal_dominance
    (realMatrix G) (μ : ℝ) hs hr (fun i => (v i).re)
  have him := realQuadratic_lower_bound_of_diagonal_dominance
    (realMatrix G) (μ : ℝ) hs hr (fun i => (v i).im)
  rw [complexQuadratic_eq_real_imaginary]
  have hsplit :
      (∑ i, Complex.normSq (v i)) =
        (∑ i, (v i).re ^ 2) + (∑ i, (v i).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_apply, pow_two]
  rw [hsplit, mul_add]
  linarith

/-- Faster large-block route: check `R=G-CCᵀ` once entrywise and its absolute
row sums. The already existing Mathlib positive Gram supplier handles `CCᵀ`.
There is no list of thousands of edges in any per-entry check. -/
theorem complexQuadratic_lower_bound_of_residual_dominance
    (G : Matrix ι ι ℚ) (C : Matrix ι κ ℚ) (R : Matrix ι ι ℚ) (μ : ℚ)
    (hentry : ∀ i j, G i j = (∑ k, C i k * C j k) + R i j)
    (hsymm : ∀ i j, R i j = R j i)
    (hrow : ∀ i, μ + ∑ j, (if i = j then 0 else |R i j|) ≤ R i i)
    (v : ι → ℂ) :
    (μ : ℝ) * (∑ i, Complex.normSq (v i)) ≤ complexQuadratic G v := by
  classical
  let Cr : Matrix ι κ ℝ := realMatrix C
  have hC := Matrix.posSemidef_self_mul_conjTranspose Cr
  have hre := realQuadratic_nonneg_of_posSemidef hC (fun i => (v i).re)
  have him := realQuadratic_nonneg_of_posSemidef hC (fun i => (v i).im)
  have hR := complexQuadratic_lower_bound_of_diagonal_dominance R μ hsymm hrow v
  have hsplit :
      complexQuadratic G v =
        realQuadratic (Cr * Crᴴ) (fun i => (v i).re) +
        realQuadratic (Cr * Crᴴ) (fun i => (v i).im) +
        complexQuadratic R v := by
    have hreal : realMatrix G = Cr * Crᴴ + realMatrix R := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_trivial]
      change (G i j : ℝ) =
        (∑ k, (C i k : ℝ) * (C j k : ℝ)) + (R i j : ℝ)
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) (hentry i j)
      simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using hcast
    rw [complexQuadratic_eq_real_imaginary G, hreal,
      complexQuadratic_eq_real_imaginary R]
    simp only [realQuadratic, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [hsplit]
  linarith

/-- Exact rational entry reconstruction is the only algebraic certificate
hypothesis. The two real matrix PSD suppliers are reused from Mathlib. -/
theorem shifted_realMatrix_posSemidef
    (G : Matrix ι ι ℚ) (C : Matrix ι κ ℚ)
    (weight : ε → ℚ) (u : ε → ι → ℚ) (slack : ι → ℚ) (μ : ℚ)
    (hentry : ∀ i j,
      G i j = (∑ k, C i k * C j k) +
        (∑ e, weight e * u e i * u e j) +
        (if i = j then slack i else 0))
    (hweight : ∀ e, 0 ≤ weight e)
    (hslack : ∀ i, μ ≤ slack i) :
    (realMatrix G - (μ : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  classical
  let Cr : Matrix ι κ ℝ := realMatrix C
  let ur : ε → ι → ℝ := fun e i => (u e i : ℝ)
  have hreal (i j : ι) :
      (G i j : ℝ) = (∑ k, (C i k : ℝ) * (C j k : ℝ)) +
        (∑ e, (weight e : ℝ) * (u e i : ℝ) * (u e j : ℝ)) +
        (if i = j then (slack i : ℝ) else 0) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) (hentry i j)
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, apply_ite,
      Rat.cast_zero] using hcast
  have hdecomposition :
      realMatrix G - (μ : ℝ) • (1 : Matrix ι ι ℝ) =
        Cr * Crᴴ +
          (∑ e, (weight e : ℝ) • Matrix.vecMulVec (ur e) (star (ur e))) +
          Matrix.diagonal (fun i => ((slack i - μ : ℚ) : ℝ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Pi.star_apply, star_trivial, smul_eq_mul]
    change (G i j : ℝ) - (μ : ℝ) * (if i = j then 1 else 0) = _
    rw [hreal i j]
    by_cases hij : i = j
    · subst j
      simp [Cr, ur, realMatrix] <;> ring
    · simp [hij, Cr, ur, realMatrix] <;> ring
  rw [hdecomposition]
  have hC : (Cr * Crᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose Cr
  have hU :
      (∑ e, (weight e : ℝ) • Matrix.vecMulVec (ur e) (star (ur e))).PosSemidef := by
    apply Matrix.posSemidef_sum Finset.univ
    intro e _
    apply (Matrix.posSemidef_vecMulVec_self_star (ur e)).smul
    exact_mod_cast hweight e
  have hD : (Matrix.diagonal (fun i => ((slack i - μ : ℚ) : ℝ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℝ) ≤ ((slack i - μ : ℚ) : ℝ)
    exact_mod_cast sub_nonneg.mpr (hslack i)
  exact (hC.add hU).add hD

/-- A rational Gram/SOS reconstruction with slack at least `μ` bounds the
complex quadratic form on every complex vector, with no reality assumption. -/
theorem complexQuadratic_lower_bound
    (G : Matrix ι ι ℚ) (C : Matrix ι κ ℚ)
    (weight : ε → ℚ) (u : ε → ι → ℚ) (slack : ι → ℚ) (μ : ℚ)
    (hentry : ∀ i j,
      G i j = (∑ k, C i k * C j k) +
        (∑ e, weight e * u e i * u e j) +
        (if i = j then slack i else 0))
    (hweight : ∀ e, 0 ≤ weight e)
    (hslack : ∀ i, μ ≤ slack i) (v : ι → ℂ) :
    (μ : ℝ) * (∑ i, Complex.normSq (v i)) ≤ complexQuadratic G v := by
  have hPSD := shifted_realMatrix_posSemidef G C weight u slack μ hentry hweight hslack
  have hre := realQuadratic_nonneg_of_posSemidef hPSD (fun i => (v i).re)
  have him := realQuadratic_nonneg_of_posSemidef hPSD (fun i => (v i).im)
  rw [realQuadratic_shift] at hre him
  rw [complexQuadratic_eq_real_imaginary]
  have hnorm :
      (∑ i, (v i).re ^ 2) + (∑ i, (v i).im ^ 2) =
        ∑ i, Complex.normSq (v i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_apply, pow_two]
  have hsplit :
      (μ : ℝ) * (∑ i, Complex.normSq (v i)) =
        (μ : ℝ) * (∑ i, (v i).re ^ 2) +
          (μ : ℝ) * (∑ i, (v i).im ^ 2) := by
    rw [← hnorm, mul_add]
  rw [hsplit]
  linarith

theorem complexQuadratic_nonneg
    (G : Matrix ι ι ℚ) (C : Matrix ι κ ℚ)
    (weight : ε → ℚ) (u : ε → ι → ℚ) (slack : ι → ℚ)
    (hentry : ∀ i j,
      G i j = (∑ k, C i k * C j k) +
        (∑ e, weight e * u e i * u e j) +
        (if i = j then slack i else 0))
    (hweight : ∀ e, 0 ≤ weight e)
    (hslack : ∀ i, 0 ≤ slack i) (v : ι → ℂ) :
    0 ≤ complexQuadratic G v := by
  simpa using complexQuadratic_lower_bound G C weight u slack 0 hentry hweight hslack v

/-- The exact mixed-pair norm sum needed to consume the uniform `1/200` margin. -/
theorem sum_mixed_normSq (c : ι → ℂ) :
    (∑ a, ∑ b, Complex.normSq (c a * conj (c b))) =
      (∑ a, Complex.normSq (c a)) ^ 2 := by
  simp only [Complex.normSq_mul, Complex.normSq_conj]
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- Quantitative conversion to the native unnormalized traces in dimension16. -/
theorem unnormalized_bound_of_normalized {S T : ℝ}
    (h : T / 16 ≤ (1599 / 200 : ℝ) * (S / 16) ^ 2) :
    3200 * T ≤ 1599 * S ^ 2 := by
  nlinarith

/-- The strict comparison used by the nuclear-norm reduction. -/
theorem strict_second_moment_of_quantitative {S T : ℝ}
    (hS : 0 < S) (h : 3200 * T ≤ 1599 * S ^ 2) :
    2 * T < S ^ 2 := by
  have hsq : 0 < S ^ 2 := sq_pos_of_pos hS
  nlinarith

end PauliDirectGramDraft
