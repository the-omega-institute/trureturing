/- GID: D5/S3/Zeros/Repulsion/CauchyGramBound
   generality: G
   mirror-B: D5/B/S3/Zeros/Repulsion/CauchyGramBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inverse-square Cauchy rows control common-frequency Gram distortion. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import OmegaBuild.Commands
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

compile_only_with_mathlib

noncomputable section

open scoped BigOperators
open Matrix

namespace D5.S3.Zeros.Repulsion.CauchyGramBound

section Field

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Totalized division supplies the desired zero diagonal automatically. -/
private def cauchy (x : ι → K) : Matrix ι ι K :=
  fun i j => (x i - x j)⁻¹

private def squareEntries (x : ι → K) : Matrix ι ι K :=
  fun i j => cauchy x i j ^ 2

private def rowSum (x : ι → K) (i : ι) : K :=
  ∑ k, cauchy x i k

private def rowSquareSum (x : ι → K) (i : ι) : K :=
  ∑ k, cauchy x i k ^ 2

@[simp] private theorem cauchy_self (x : ι → K) (i : ι) : cauchy x i i = 0 := by
  simp [cauchy]

private theorem cauchy_swap (x : ι → K) (i j : ι) :
    cauchy x j i = -cauchy x i j := by
  unfold cauchy
  rw [show x j - x i = -(x i - x j) by ring, inv_neg]

/-- The two endpoint corrections are essential; the ordinary partial-fraction
identity holds only for three distinct nodes. -/
private theorem summand_identity (x : ι → K) (hx : Function.Injective x)
    [DecidableEq ι] (i j : ι) (hij : i ≠ j) (k : ι) :
    cauchy x i k * cauchy x k j =
      cauchy x i j * (cauchy x i k - cauchy x j k) -
        (if k = i then cauchy x i j ^ 2 else 0) -
        (if k = j then cauchy x i j ^ 2 else 0) := by
  classical
  by_cases hki : k = i
  · subst k
    rw [cauchy_self, cauchy_swap x i j]
    simp only [cauchy_self, zero_mul, if_pos rfl, if_neg hij, if_true, zero_sub]
    ring
  · by_cases hkj : k = j
    · subst k
      simp only [cauchy_self, mul_zero, sub_zero, if_neg hij.symm,
        if_pos rfl, if_true]
      ring
    · simp only [if_neg hki, if_neg hkj, sub_zero]
      unfold cauchy
      have h1 : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
      have h2 : x i - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm hki))
      have h3 : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hkj)
      have h4 : x j - x k ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm hkj))
      field_simp [h1, h2, h3, h4]
      <;> ring

/-- Entrywise off-diagonal form of the finite Cauchy commutator identity. -/
private theorem square_off_diagonal (x : ι → K) (hx : Function.Injective x)
    (i j : ι) (hij : i ≠ j) :
    ∑ k, cauchy x i k * cauchy x k j =
      cauchy x i j * (rowSum x i - rowSum x j) -
        2 * cauchy x i j ^ 2 := by
  classical
  calc
    _ = ∑ k, (cauchy x i j * (cauchy x i k - cauchy x j k) -
          (if k = i then cauchy x i j ^ 2 else 0) -
          (if k = j then cauchy x i j ^ 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact summand_identity x hx i j hij k
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [rowSum]
      <;> ring

private theorem square_diagonal (x : ι → K) (i : ι) :
    ∑ k, cauchy x i k * cauchy x k i = -rowSquareSum x i := by
  calc
    _ = ∑ k, -(cauchy x i k ^ 2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cauchy_swap x i k]
      ring
    _ = _ := by rw [Finset.sum_neg_distrib]; rfl

/-- A^2 = RA - AR - S - 2B for arbitrary distinct field-valued nodes.
This algebraic form does not need a separation constant or a nonempty index. -/
private theorem cauchy_commutator (x : ι → K) (hx : Function.Injective x)
    [DecidableEq ι] :
    cauchy x * cauchy x =
      Matrix.diagonal (rowSum x) * cauchy x -
        cauchy x * Matrix.diagonal (rowSum x) -
        Matrix.diagonal (rowSquareSum x) -
        (2 : K) • squareEntries x := by
  ext i j
  change (cauchy x * cauchy x) i j =
    (Matrix.diagonal (rowSum x) * cauchy x) i j -
      (cauchy x * Matrix.diagonal (rowSum x)) i j -
      Matrix.diagonal (rowSquareSum x) i j -
      (2 : K) * (cauchy x i j ^ 2)
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [square_diagonal]
    simp
  · rw [square_off_diagonal x hx i j hij, if_neg hij]
    ring

end Field

section Quadratic

variable {ι : Type*} [Fintype ι]

/-- Twice a real scalar product is bounded by the two squared complex norms. -/
private theorem twice_re_conj_mul_le (z w : ℂ) :
    2 * (star z * w).re ≤ Complex.normSq z + Complex.normSq w := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

/-- Symmetric nonnegative B has real quadratic form at most its weighted row
sum, with no absolute first-power Cauchy row sum. -/
private theorem symmetric_nonnegative_quadratic_bound (B : Matrix ι ι ℝ)
    (hB : ∀ i j, B i j = B j i) (hpos : ∀ i j, 0 ≤ B i j)
    (v : ι → ℂ) :
    (∑ i, ∑ j, B i j * (star (v i) * v j).re) ≤
      ∑ i, (∑ j, B i j) * Complex.normSq (v i) := by
  have hpair :
      2 * (∑ i, ∑ j, B i j * (star (v i) * v j).re) ≤
        ∑ i, ∑ j, B i j *
          (Complex.normSq (v i) + Complex.normSq (v j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left
      (twice_re_conj_mul_le (v i) (v j)) (hpos i j)
    nlinarith
  have hleft :
      (∑ i, ∑ j, B i j * Complex.normSq (v i)) =
        ∑ i, (∑ j, B i j) * Complex.normSq (v i) := by
    simp_rw [Finset.sum_mul]
  have hright :
      (∑ i, ∑ j, B i j * Complex.normSq (v j)) =
        ∑ i, (∑ j, B i j) * Complex.normSq (v i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hB i j]
  have htotal :
      (∑ i, ∑ j, B i j *
        (Complex.normSq (v i) + Complex.normSq (v j))) =
        2 * (∑ i, (∑ j, B i j) * Complex.normSq (v i)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hleft, hright]
    ring
  rw [htotal] at hpair
  linarith

/-- For a Hermitian eigenvector, the expected commutator with ANY R vanishes.
No Hermitian or diagonal hypothesis on R is needed. -/
private theorem eigenvector_commutator_expectation (H R : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (v : ι → ℂ) (t : ℝ)
    (hv : H *ᵥ v = (t : ℂ) • v) :
    star v ⬝ᵥ ((R * H - H * R) *ᵥ v) = 0 := by
  have hadjoint (w : ι → ℂ) :
      star v ⬝ᵥ (H *ᵥ w) = star (H *ᵥ v) ⬝ᵥ w := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH.eq]
  simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
  rw [hv, Matrix.mulVec_smul, dotProduct_smul, hadjoint, hv]
  simp [star_smul, smul_dotProduct]

end Quadratic

section EigenvalueBridge

variable {ι : Type*} [Fintype ι]

/-- The quadratic expression uses the conjugate-linear-first convention. -/
private def quadratic (v : ι → ℂ) (A : Matrix ι ι ℂ) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v)

private def mass (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

private def complexCast (B : Matrix ι ι ℝ) : Matrix ι ι ℂ := fun i j => (B i j : ℂ)

@[simp] private theorem quadratic_add (v : ι → ℂ) (A B : Matrix ι ι ℂ) :
    quadratic v (A + B) = quadratic v A + quadratic v B := by
  simp only [quadratic, Matrix.add_mulVec, dotProduct_add]

@[simp] private theorem quadratic_smul (v : ι → ℂ) (a : ℂ) (A : Matrix ι ι ℂ) :
    quadratic v (a • A) = a * quadratic v A := by
  simp only [quadratic, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem star_dot_self_eq_mass (v : ι → ℂ) :
    star v ⬝ᵥ v = (mass v : ℂ) := by
  simp only [dotProduct, mass, Complex.ofReal_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Complex.star_def] using
    (Complex.normSq_eq_conj_mul_self (z := v i)).symm

private theorem quadratic_diagonal (s : ι → ℝ) (v : ι → ℂ) [DecidableEq ι] :
    quadratic v (Matrix.diagonal (fun i => (s i : ℂ))) =
      ((∑ i, s i * Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [quadratic, dotProduct, Complex.ofReal_sum,
    Matrix.mulVec_diagonal, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (s i : ℂ) * (star (v i) * v i) := by ring
    _ = _ := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_mul]

private theorem quadratic_real_matrix_re (B : Matrix ι ι ℝ) (v : ι → ℂ) :
    (quadratic v (complexCast B)).re =
      ∑ i, ∑ j, B i j * (star (v i) * v j).re := by
  change (∑ i, star (v i) * (∑ j, (B i j : ℂ) * v j)).re = _
  simp_rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show star (v i) * ((B i j : ℂ) * v j) =
      (B i j : ℂ) * (star (v i) * v j) by ring]
  simp only [Complex.re_ofReal_mul]

/-- Pure scalar-matrix algebra: H = -iA, with no spectral premise. -/
private theorem hermitianized_square_identity (A R S B : Matrix ι ι ℂ)
    (hA : A * A = R * A - A * R - S - (2 : ℂ) • B) :
    let H := (-Complex.I) • A
    H * H = (-Complex.I) • (R * H - H * R) + S + (2 : ℂ) • B := by
  dsimp only
  have hi : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    simpa only [neg_mul_neg] using Complex.I_mul_I
  have hsquare : ((-Complex.I) • A) * ((-Complex.I) • A) = -(A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hi, neg_one_smul]
  have hcomm : (-Complex.I) •
      (R * ((-Complex.I) • A) - ((-Complex.I) • A) * R) =
        A * R - R * A := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      hi, neg_one_smul, neg_sub]
  rw [hsquare, hcomm, hA]
  abel

/-- The exact eigenvector square expectation, including its real normalization. -/
private theorem quadratic_square_of_eigenvector (H : Matrix ι ι ℂ)
    (v : ι → ℂ) (t : ℝ) (hv : H *ᵥ v = (t : ℂ) • v) :
    quadratic v (H * H) = ((t ^ 2 * mass v : ℝ) : ℂ) := by
  unfold quadratic
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [star_dot_self_eq_mass, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The eigenvalue-square estimate from the actual square decomposition and
real symmetric B with nonnegative entries. No inverse Gram matrix occurs. -/
private theorem eigenvalue_square_le_of_decomposition (H R : Matrix ι ι ℂ)
    (B : Matrix ι ι ℝ) [DecidableEq ι]
    (hH : H.IsHermitian)
    (hB : ∀ i j, B i j = B j i) (hpos : ∀ i j, 0 ≤ B i j)
    (hsquare : H * H = (-Complex.I) • (R * H - H * R) +
      Matrix.diagonal (fun i => ((∑ j, B i j : ℝ) : ℂ)) +
      (2 : ℂ) • complexCast B)
    (M : ℝ) (hrow : ∀ i, ∑ j, B i j ≤ M)
    (v : ι → ℂ) (t : ℝ) (hv : H *ᵥ v = (t : ℂ) • v)
    (hne : v ≠ 0) : t ^ 2 ≤ 3 * M := by
  have hcomm : quadratic v (R * H - H * R) = 0 :=
    eigenvector_commutator_expectation H R hH v t hv
  have hsq := quadratic_square_of_eigenvector H v t hv
  have he : t ^ 2 * mass v =
      (∑ i, (∑ j, B i j) * Complex.normSq (v i)) +
        2 * (quadratic v (complexCast B)).re := by
    have h : ((t ^ 2 * mass v : ℝ) : ℂ) =
        ((∑ i, (∑ j, B i j) * Complex.normSq (v i) : ℝ) : ℂ) +
          ((2 : ℝ) : ℂ) * quadratic v (complexCast B) := by
      calc
        _ = quadratic v (H * H) := hsq.symm
        _ = _ := by
          rw [hsquare, quadratic_add, quadratic_add, quadratic_smul,
            hcomm, mul_zero, zero_add, quadratic_diagonal, quadratic_smul]
          norm_num
    simpa only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul]
      using congrArg Complex.re h
  have hquad : (quadratic v (complexCast B)).re ≤
      ∑ i, (∑ j, B i j) * Complex.normSq (v i) := by
    rw [quadratic_real_matrix_re]
    exact symmetric_nonnegative_quadratic_bound B hB hpos v
  have hweight : (∑ i, (∑ j, B i j) * Complex.normSq (v i)) ≤ M * mass v := by
    calc
      _ ≤ ∑ i, M * Complex.normSq (v i) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hrow i) (Complex.normSq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have henergy : t ^ 2 * mass v ≤ (3 * M) * mass v := by
    nlinarith
  have hmass : 0 < mass v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hi' : v i ≠ 0 := by simpa using hi
    have hp : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi'
    unfold mass
    exact hp.trans_le (Finset.single_le_sum
      (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))
  exact le_of_mul_le_mul_right henergy hmass

/-- The actual complex Cauchy matrix associated with real nodes. -/
private def realCauchy (x : ι → ℝ) : Matrix ι ι ℂ :=
  cauchy (fun i => (x i : ℂ))

private def hermitianCauchy (x : ι → ℝ) : Matrix ι ι ℂ :=
  (-Complex.I) • realCauchy x

private theorem realCauchy_star_entry (x : ι → ℝ) (i j : ι) :
    star (realCauchy x i j) = realCauchy x i j := by
  simp [realCauchy, cauchy, Complex.star_def]

private theorem hermitianCauchy_isHermitian (x : ι → ℝ) :
    (hermitianCauchy x).IsHermitian := by
  change (hermitianCauchy x)ᴴ = hermitianCauchy x
  ext i j
  change star ((-Complex.I) * realCauchy x j i) =
    (-Complex.I) * realCauchy x i j
  rw [star_mul, realCauchy_star_entry]
  rw [show realCauchy x j i = -realCauchy x i j from
    cauchy_swap (fun k => (x k : ℂ)) i j]
  have hi : star (-Complex.I) = Complex.I := by simp [Complex.star_def]
  rw [hi]
  ring

/-- The square decomposition is proved for the actual Cauchy entries,
rather than supplied as a Hilbert-bound hypothesis. -/
private theorem hermitianCauchy_square (x : ι → ℝ) (hx : Function.Injective x)
    [DecidableEq ι] :
    let H := hermitianCauchy x
    let R := Matrix.diagonal (fun i => ((rowSum x i : ℝ) : ℂ))
    H * H = (-Complex.I) • (R * H - H * R) +
      Matrix.diagonal (fun i => ((rowSquareSum x i : ℝ) : ℂ)) +
      (2 : ℂ) • complexCast (squareEntries x) := by
  have hc := cauchy_commutator (fun i => (x i : ℂ))
    (Complex.ofReal_injective.comp hx)
  have hentry (i j : ι) :
      cauchy (fun k => (x k : ℂ)) i j = ((cauchy x i j : ℝ) : ℂ) := by
    simp only [cauchy, Complex.ofReal_inv, Complex.ofReal_sub]
  have hrows : rowSum (fun k => (x k : ℂ)) =
      (fun i => ((rowSum x i : ℝ) : ℂ)) := by
    funext i
    simp only [rowSum, hentry, Complex.ofReal_sum]
  have hsums : rowSquareSum (fun k => (x k : ℂ)) =
      (fun i => ((rowSquareSum x i : ℝ) : ℂ)) := by
    funext i
    simp only [rowSquareSum, hentry, Complex.ofReal_sum, Complex.ofReal_pow]
  have hsquares : squareEntries (fun k => (x k : ℂ)) =
      complexCast (squareEntries x) := by
    ext i j
    simp only [squareEntries, complexCast, hentry, Complex.ofReal_pow]
  have hA : realCauchy x * realCauchy x =
      Matrix.diagonal (fun i => ((rowSum x i : ℝ) : ℂ)) * realCauchy x -
      realCauchy x * Matrix.diagonal (fun i => ((rowSum x i : ℝ) : ℂ)) -
      Matrix.diagonal (fun i => ((rowSquareSum x i : ℝ) : ℂ)) -
      (2 : ℂ) • complexCast (squareEntries x) := by
    simpa only [realCauchy, hrows, hsums, hsquares] using hc
  simpa only [hermitianCauchy] using
    hermitianized_square_identity (realCauchy x)
      (Matrix.diagonal (fun i => ((rowSum x i : ℝ) : ℂ)))
      (Matrix.diagonal (fun i => ((rowSquareSum x i : ℝ) : ℂ)))
      (complexCast (squareEntries x)) hA

/-- Inverse-square Cauchy rows bound every real Hermitian eigenvalue. -/
private theorem cauchy_eigenvalue_square_le (x : ι → ℝ) (hx : Function.Injective x)
    [DecidableEq ι] (M : ℝ) (hrow : ∀ i, rowSquareSum x i ≤ M)
    (v : ι → ℂ) (t : ℝ)
    (hv : hermitianCauchy x *ᵥ v = (t : ℂ) • v) (hne : v ≠ 0) :
    t ^ 2 ≤ 3 * M := by
  refine eigenvalue_square_le_of_decomposition (hermitianCauchy x)
    (Matrix.diagonal (fun i => ((rowSum x i : ℝ) : ℂ))) (squareEntries x)
    (hermitianCauchy_isHermitian x) ?_ ?_ ?_ M ?_ v t hv hne
  · intro i j
    change cauchy x i j ^ 2 = cauchy x j i ^ 2
    rw [cauchy_swap x i j]
    ring
  · intro i j
    exact sq_nonneg (cauchy x i j)
  · simpa only [rowSquareSum, squareEntries] using hermitianCauchy_square x hx
  · intro i
    exact hrow i

end EigenvalueBridge

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

private theorem cauchy_opNorm_le (x : ι → ℝ) (hx : Function.Injective x)
    (K : ℝ) (hK : 0 ≤ K) (hrow : ∀ i, 3 * rowSquareSum x i ≤ K ^ 2) :
    ‖realCauchy x‖ ≤ K := by
  let H := hermitianCauchy x
  have hH : H.IsHermitian := hermitianCauchy_isHermitian x
  have he (j : ι) : ‖(hH.eigenvalues j : ℂ)‖ ≤ K := by
    have hne : (hH.eigenvectorBasis j).ofLp ≠ 0 := by
      intro he
      apply hH.eigenvectorBasis.orthonormal.ne_zero j
      ext i
      exact congrFun he i
    have hh := cauchy_eigenvalue_square_le x hx (K ^ 2 / 3)
      (fun i => by linarith [hrow i])
      (hH.eigenvectorBasis j).ofLp (hH.eigenvalues j)
      (by
        ext i
        simpa only [H, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
          smul_eq_mul] using! congrFun (hH.mulVec_eigenvectorBasis j) i) hne
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hn : ‖H‖ ≤ K := by
    rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hK).mpr he
  simpa only [H, hermitianCauchy, norm_smul, norm_neg,
    Complex.norm_I, one_mul] using hn

private theorem cauchy_bilinear_le (x : ι → ℝ) (hx : Function.Injective x)
    (K : ℝ) (hK : 0 ≤ K) (hrow : ∀ i, 3 * rowSquareSum x i ≤ K ^ 2)
    (u v : EuclideanSpace ℂ ι) :
    ‖star (⇑u) ⬝ᵥ (realCauchy x *ᵥ ⇑v)‖ ≤ K * ‖u‖ * ‖v‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (realCauchy x)
  have hn : ‖T‖ ≤ K := cauchy_opNorm_le x hx K hK hrow
  change ‖star (⇑u) ⬝ᵥ ⇑(T v)‖ ≤ _
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  calc
    _ ≤ ‖u‖ * ‖T v‖ := norm_inner_le_norm u (T v)
    _ ≤ ‖u‖ * (K * ‖v‖) := mul_le_mul_of_nonneg_left
      ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v)))
      (norm_nonneg u)
    _ = _ := by ring

private theorem cauchy_quadratic_le (x : ι → ℝ) (hx : Function.Injective x)
    (K : ℝ) (hK : 0 ≤ K) (hrow : ∀ i, 3 * rowSquareSum x i ≤ K ^ 2)
    (v : ι → ℂ) :
    ‖quadratic v (realCauchy x)‖ ≤ K * ∑ i, ‖v i‖ ^ 2 := by
  have h := cauchy_bilinear_le x hx K hK hrow
    (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  simpa only [quadratic, mul_assoc, ← pow_two,
    EuclideanSpace.norm_sq_eq] using h

end Operator
section ExponentialGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def phase (x t : ℝ) : ℂ := Complex.exp ((x : ℂ) * t * Complex.I)

private theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem phase_conj_mul (x y t : ℝ) :
    star (phase x t) * phase y t = phase (y - x) t := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

private def modulated (x : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  c i * phase (x i) t

private theorem modulated_norm_sq (x : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i : ι) :
    ‖modulated x c t i‖ ^ 2 = ‖c i‖ ^ 2 := by
  simp [modulated, norm_mul, phase_norm]

private theorem modulated_product (x : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i j : ι) :
    star (modulated x c t i) * modulated x c t j =
      (star (c i) * c j) * phase (x j - x i) t := by
  simp only [modulated, star_mul]
  calc
    _ = (star (c i) * c j) * (star (phase (x i) t) * phase (x j) t) := by ring
    _ = _ := by rw [phase_conj_mul]

private theorem integral_modulated_product (x : ι → ℝ) (hx : Function.Injective x)
    (c : ι → ℂ) (a b : ℝ) (i j : ι) :
    (∫ t in a..b, star (modulated x c t i) * modulated x c t j) =
      (if i = j then (((b - a) * ‖c i‖ ^ 2 : ℝ) : ℂ) else 0) +
      Complex.I *
        (star (modulated x c b i) * realCauchy x i j * modulated x c b j -
          star (modulated x c a i) * realCauchy x i j * modulated x c a j) := by
  by_cases hij : i = j
  · subst j
    have hs (t : ℝ) : star (modulated x c t i) * modulated x c t i =
        (‖c i‖ ^ 2 : ℝ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, modulated_norm_sq]
    simp_rw [hs]
    simp [realCauchy, cauchy, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.real_smul]
  · have hgap : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm hij))
    have hgapC : ((x j - x i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hgap
    have hexp : ((x j - x i : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero hgapC Complex.I_ne_zero
    simp_rw [modulated_product]
    rw [intervalIntegral.integral_const_mul]
    have hp : (∫ t in a..b, phase (x j - x i) t) =
        (phase (x j - x i) b - phase (x j - x i) a) /
          (((x j - x i : ℝ) : ℂ) * Complex.I) := by
      have harg (t : ℝ) : (((x j - x i : ℝ) : ℂ) * t) * Complex.I =
          (((x j - x i : ℝ) : ℂ) * Complex.I) * t := by ring
      simpa only [phase, harg] using integral_exp_mul_complex
          (a := a) (b := b) hexp
    rw [hp, if_neg hij]
    have hb : star (modulated x c b i) * realCauchy x i j * modulated x c b j =
        ((star (c i) * c j) * phase (x j - x i) b) * realCauchy x i j := by
      rw [mul_right_comm, modulated_product]
    have ha : star (modulated x c a i) * realCauchy x i j * modulated x c a j =
        ((star (c i) * c j) * phase (x j - x i) a) * realCauchy x i j := by
      rw [mul_right_comm, modulated_product]
    rw [hb, ha]
    simp only [realCauchy, cauchy, Complex.ofReal_sub, zero_add]
    have hji : (x j : ℂ) - x i ≠ 0 := by exact_mod_cast hgap
    have hij' : (x i : ℂ) - x j ≠ 0 := sub_ne_zero.mpr
      (by exact_mod_cast hx.ne hij)
    field_simp [hji, hij', Complex.I_ne_zero]
    <;> ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring

private theorem norm_sum_sq (v : ι → ℂ) :
    ((‖∑ i, v i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, star (v i) * v j := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
  exact Finset.sum_comm

private theorem quadratic_eq_sum (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    quadratic v A = ∑ i, ∑ j, star (v i) * A i j * v j := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc,
    Pi.star_apply]

private theorem integral_gram_identity (x : ι → ℝ) (hx : Function.Injective x)
    (c : ι → ℂ) (a b : ℝ) :
    (((∫ t in a..b, ‖∑ i, modulated x c t i‖ ^ 2) -
      (b - a) * ∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) =
      Complex.I * (quadratic (modulated x c b) (realCauchy x) -
        quadratic (modulated x c a) (realCauchy x)) := by
  have hint (i j : ι) : IntervalIntegrable
      (fun t => star (modulated x c t i) * modulated x c t j)
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    unfold modulated phase
    fun_prop
  have hsum (i : ι) : IntervalIntegrable
      (fun t => ∑ j, star (modulated x c t i) * modulated x c t j)
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    unfold modulated phase
    fun_prop
  rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  simp_rw [norm_sum_sq]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hsum i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hint _ j),
    integral_modulated_product x hx c a b]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← Finset.mul_sum, Finset.sum_sub_distrib, quadratic_eq_sum,
    Complex.ofReal_mul, Complex.ofReal_sum]
  ring

/-- The complete finite-family exponential Gram estimate from inverse-square
Cauchy rows. The interval is oriented, and all finite cardinalities are allowed. -/
theorem exponential_gram_distortion_le (n : ℕ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (K : ℝ) (hK : 0 ≤ K)
    (hrow : ∀ i, 3 * (∑ j, ((x i - x j)⁻¹) ^ 2) ≤ K ^ 2)
    (c : Fin n → ℂ) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ j, c j * Complex.exp ((x j : ℂ) * t * Complex.I)‖ ^ 2) -
      (b - a) * ∑ j, ‖c j‖ ^ 2| ≤ 2 * K * ∑ j, ‖c j‖ ^ 2 := by
  have hr : ∀ i, 3 * rowSquareSum x i ≤ K ^ 2 := by
    simpa only [rowSquareSum, cauchy] using hrow
  have hb := cauchy_quadratic_le x hx K hK hr (modulated x c b)
  have ha := cauchy_quadratic_le x hx K hK hr (modulated x c a)
  simp only [modulated_norm_sq] at hb ha
  have he := integral_gram_identity x hx c a b
  have hn := congrArg norm he
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn
  change |(∫ t in a..b, ‖∑ i, modulated x c t i‖ ^ 2) -
    (b - a) * ∑ i, ‖c i‖ ^ 2| ≤ _
  rw [hn]
  exact (norm_sub_le _ _).trans (by linarith)

end ExponentialGram

#print axioms exponential_gram_distortion_le

end D5.S3.Zeros.Repulsion.CauchyGramBound
