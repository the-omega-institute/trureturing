/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/LyapunovPlane
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/LyapunovPlane
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: A faithful actual complementary modulus has a positive Lyapunov price and an exact retained-plane identity. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.MassComparison
import D5.S3.Quantum.Matrix.QuadraticModulus.CoordinateTransport
import Mathlib.Tactic.NoncommRing

/-!
# The faithful complementary price

The Lyapunov solution is constructed in the actual modulus eigenbasis.
Its positivity follows from its own eigenvectors and the SAME positive
price, rather than a fitted positive covariance. The trace identity retains
the noncommuting square difference and the complete plane price.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hermitian_lyapunov_solution
    {T : Matrix ι ι ℂ} (hT : T.PosDef)
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    ∃ N : Matrix ι ι ℂ, N.IsHermitian ∧ T * N + N * T = D := by
  let φ := Matrix.conjStarAlgAut ℂ _ hT.isHermitian.eigenvectorUnitary
  let d := φ.symm D
  let t := hT.isHermitian.eigenvalues
  let M : Matrix ι ι ℂ := fun i j => d i j / ((t i + t j : ℝ) : ℂ)
  have hd : d.IsHermitian := by
    change star (φ.symm D) = _
    rw [← map_star, hD]
  have hM : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [M, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [hd.apply, add_comm]
  refine ⟨φ M, ?_, ?_⟩
  · change star (φ M) = _
    rw [← map_star, hM]
  · have hdiag : T = φ (Matrix.diagonal (fun i => (t i : ℂ))) :=
      hT.isHermitian.spectral_theorem
    rw [hdiag, ← map_mul, ← map_mul, ← map_add]
    have he : Matrix.diagonal (fun i => (t i : ℂ)) * M +
        M * Matrix.diagonal (fun i => (t i : ℂ)) = d := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, M]
      have hn : ((t i + t j : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (add_pos (hT.eigenvalues_pos i) (hT.eigenvalues_pos j))
      push_cast
      field_simp
      ring
    rw [he]
    exact φ.apply_symm_apply D

private theorem lyapunov_solution_nonneg
    {T N D : Matrix ι ι ℂ} (hT : T.PosDef) (hN : N.IsHermitian)
    (hD : D.PosSemidef) (he : T * N + N * T = D) : N.PosSemidef := by
  apply hN.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : ι → ℂ := hN.eigenvectorBasis i
  let λ := hN.eigenvalues i
  have hv : v ≠ 0 := by
    intro hz
    have hn := hN.eigenvectorBasis.orthonormal.norm_eq_one i
    have hvz : hN.eigenvectorBasis i = 0 := by ext j; exact congrFun hz j
    rw [hvz, norm_zero] at hn
    norm_num at hn
  have hev : N *ᵥ v = λ • v := hN.mulVec_eigenvectorBasis i
  have hcomm : star v ⬝ᵥ (N *ᵥ (T *ᵥ v)) =
      (λ : ℂ) * (star v ⬝ᵥ (T *ᵥ v)) := by
    have hs := hN.star_dotProduct_mulVec_comm (T *ᵥ v) v
    rw [hev] at hs
    simpa only [dotProduct_smul, star_smul, star_star, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul] using congrArg star hs
  have hquad : (star v ⬝ᵥ (D *ᵥ v)).re =
      2 * λ * (star v ⬝ᵥ (T *ᵥ v)).re := by
    rw [← he, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, dotProduct_smul, hcomm]
    simp only [map_add, RCLike.real_smul_eq_coe_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hpos := hT.re_dotProduct_pos hv
  have hn := hD.re_dotProduct_nonneg v
  rw [hquad] at hn
  change 0 ≤ λ
  nlinarith

/-- The SAME faithful T and positive price D supply an actual positive
Hermitian Lyapunov solution, without assuming such a solution or an
independent positive-map fit. Empty complementary carriers are included. -/
theorem exists_positive_lyapunov_price
    {T D : Matrix ι ι ℂ} (hT : T.PosDef) (hD : D.PosSemidef) :
    ∃ N : Matrix ι ι ℂ, N.PosSemidef ∧ T * N + N * T = D := by
  obtain ⟨N, hN, he⟩ := hermitian_lyapunov_solution hT hD.isHermitian
  exact ⟨N, lyapunov_solution_nonneg hT hN hD he, he⟩

/-- The trace uses the actual noncommuting difference T-U. Both quadratic
terms are retained, with no commuting or independently fitted factors. -/
theorem lyapunov_square_trace (T U N D : Matrix ι ι ℂ)
    (hN : T * N + N * T = D) :
    (D * (T - U)).trace = (N * (T ^ 2 - U ^ 2)).trace +
      (N * (T - U) ^ 2).trace := by
  have hC : T ^ 2 - U ^ 2 = T * (T - U) + (T - U) * T - (T - U) ^ 2 := by
    noncomm_ring
  rw [← hN, Matrix.add_mul, Matrix.trace_add, hC]
  simp only [mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add]
  rw [Matrix.mul_assoc T N (T - U),
    Matrix.trace_mul_comm T (N * (T - U)), Matrix.mul_assoc N (T - U) T,
    Matrix.mul_assoc N T (T - U)]
  abel

/-- The actual complementary square C fixes the full quadratic trace
term in the evaluated covariance price. The scalar terms, full plane
price and positive weighted square remain present on the SAME data. -/
theorem faithful_covariance_price_decomposition
    (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (F W₀ : Matrix ι (Fin 2) ℂ) (μ : ℝ)
    (T U : Matrix ι ι ℂ) (hT : T.PosDef)
    (hDp : D.toBlocks₂₂.PosSemidef)
    (hP : quadraticModulus (blockOriginal h B W₀) =
      Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T)
    (hC : T ^ 2 - U ^ 2 = columnCovariance F) :
    ∃ N : Matrix ι ι ℂ, N.PosSemidef ∧ T * N + N * T = D.toBlocks₂₂ ∧
      fixedBlockPriceValue h B D E F W₀ =
        ((D.toBlocks₂₂ * U).trace.re -
          ∑ a : Fin 2, ((E a).toBlocks₂₂ * B a).trace.re) +
        (D (Sum.inl ()) (Sum.inl ())).re * μ -
        (∑ a : Fin 2, (E a (Sum.inl ()) (Sum.inl ())).re * h a) +
        (N * (T - U) ^ 2).trace.re + (N * columnCovariance F).trace.re -
          2 * fiberSupportValue h B F (testCoupling E) := by
  obtain ⟨N, hN, he⟩ := exists_positive_lyapunov_price hT hDp
  refine ⟨N, hN, he, ?_⟩
  have htr := congrArg Complex.re (lyapunov_square_trace T U N D.toBlocks₂₂ he)
  rw [hC, map_add, mul_sub, Matrix.trace_sub, map_sub] at htr
  have hblock : (D * quadraticModulus (blockOriginal h B W₀)).trace.re =
      (D (Sum.inl ()) (Sum.inl ())).re * μ + (D.toBlocks₂₂ * T).trace.re := by
    rw [hP]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.toBlocks₂₂, Complex.mul_re]
  unfold fixedBlockPriceValue diagonalTestPairing
  rw [hblock]
  simp only [map_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Finset.sum_add_distrib]
  linarith

end D5.S3.Quantum.Matrix.QuadraticModulus
