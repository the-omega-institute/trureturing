/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/SignedSquareLoss
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/SignedSquareLoss
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The full actual supported square loss and signed remainder give the exact fixed-price gap. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.LyapunovPlane
import D5.S3.Quantum.Matrix.QuadraticModulus.SourceCharts
import D5.S3.Quantum.Matrix.QuadraticModulus.RectangularPadding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The signed price and its positive square loss

Both half powers are spectral on the SAME actual modulus, zero on its
kernel. The full complex overlap is retained. The identity applies to the
actual Hermitian pair and its exact square equation; it does not replace
that pair by independently fitted positive moments.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {n : Type*} [Fintype n] [DecidableEq n]

private def sourceHalf {P : Matrix n n ℂ} (hP : P.IsHermitian) : Matrix n n ℂ :=
  hP.cfc Real.sqrt

private def inverseHalf {P : Matrix n n ℂ} (hP : P.IsHermitian) : Matrix n n ℂ :=
  hP.cfc (fun t => (Real.sqrt t)⁻¹)

private theorem sourceHalf_isHermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (sourceHalf hP).IsHermitian := by
  rw [sourceHalf, ← hP.cfc_eq]
  exact cfc_predicate _ _

private theorem inverseHalf_isHermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (inverseHalf hP).IsHermitian := by
  rw [inverseHalf, ← hP.cfc_eq]
  exact cfc_predicate _ _

private theorem half_grams {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (sourceHalf hP.isHermitian)ᴴ * sourceHalf hP.isHermitian = P ∧
      (inverseHalf hP.isHermitian)ᴴ * inverseHalf hP.isHermitian =
        supportedInverse hP.isHermitian ∧
      (inverseHalf hP.isHermitian)ᴴ * sourceHalf hP.isHermitian =
        supportProjection hP.isHermitian := by
  simp only [(sourceHalf_isHermitian _).eq, (inverseHalf_isHermitian _).eq]
  constructor
  · conv_rhs => rw [hP.isHermitian.spectral_theorem]
    unfold sourceHalf Matrix.IsHermitian.cfc
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    apply congrArg Matrix.diagonal
    funext i
    simp only [Function.comp_def, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  constructor
  · unfold inverseHalf supportedInverse Matrix.IsHermitian.cfc
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    apply congrArg Matrix.diagonal
    funext i
    simp only [Function.comp_def, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  · unfold inverseHalf sourceHalf supportProjection Matrix.IsHermitian.cfc
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : hP.isHermitian.eigenvalues i = 0
    · simp [Function.comp_def, hi]
    · have hs : Real.sqrt (hP.isHermitian.eigenvalues i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm hi)))
      simp [Function.comp_def, hi, hs]

private theorem gram_inner (A B : Matrix n n ℂ) (x y : n → ℂ) :
    inner ℂ (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 (B *ᵥ y)) =
      star x ⬝ᵥ ((Aᴴ * B) *ᵥ y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

private theorem sourceHalf_eq_sqrt {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    sourceHalf hP.isHermitian = CFC.sqrt P := by
  rw [sourceHalf, ← hP.isHermitian.cfc_eq]
  exact (CFC.sqrt_eq_real_sqrt P hP.nonneg).symm

private theorem inverseHalf_eq_sqrt {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    inverseHalf hP.isHermitian = CFC.sqrt (supportedInverse hP.isHermitian) := by
  have hh := (half_grams hP).2.1
  rw [(inverseHalf_isHermitian _).eq] at hh
  have hp : 0 ≤ inverseHalf hP.isHermitian := by
    unfold inverseHalf Matrix.IsHermitian.cfc
    rw [Matrix.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.PosSemidef.diagonal (fun i => by
      exact_mod_cast inv_nonneg.mpr (Real.sqrt_nonneg (hP.isHermitian.eigenvalues i)))).mul_mul_conjTranspose_same
        (hP.isHermitian.eigenvectorUnitary : Matrix n n ℂ) |>.nonneg
  exact (CFC.sqrt_unique hh hp).symm

/-- The actual positive output-dependent square loss, retaining all
complex phases and the full kernel branches. -/
def actualSquareLoss {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (H : Fin 2 → Matrix n n ℂ) (x : n → ℂ) (y : Fin 2 → n → ℂ) : ℝ :=
  ∑ a : Fin 2, ‖(WithLp.toLp 2 (CFC.sqrt (supportedInverse hP) *ᵥ (H a *ᵥ x)) : EuclideanSpace ℂ n) -
    WithLp.toLp 2 (CFC.sqrt P *ᵥ y a)‖ ^ 2

theorem actualSquareLoss_nonneg {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (H : Fin 2 → Matrix n n ℂ) (x : n → ℂ) (y : Fin 2 → n → ℂ) :
    0 ≤ actualSquareLoss hP H x y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Expansion of the SAME square loss. Both kernelcross conditions are
derived from the actual Hermitian square equation before any inverse is used. -/
theorem actualSquareLoss_expansion {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (H : Fin 2 → Matrix n n ℂ) (hH : ∀ a, (H a).IsHermitian)
    (hsq : (∑ a : Fin 2, H a ^ 2) = P ^ 2)
    (x : n → ℂ) (y : Fin 2 → n → ℂ) :
    actualSquareLoss hP.isHermitian H x y =
      (∑ a : Fin 2, (star x ⬝ᵥ ((H a * supportedInverse hP.isHermitian * H a) *ᵥ x)).re) -
      2 * (∑ a : Fin 2, (star (y a) ⬝ᵥ (H a *ᵥ x)).re) +
      (∑ a : Fin 2, (star (y a) ⬝ᵥ (P *ᵥ y a)).re) := by
  obtain ⟨hS, hI, hIS⟩ := half_grams hP
  have hc := actual_source_support_crosses hP.isHermitian H hH hsq
  have hterm (a : Fin 2) :
      ‖(WithLp.toLp 2 (inverseHalf hP.isHermitian *ᵥ (H a *ᵥ x)) : EuclideanSpace ℂ n) -
          WithLp.toLp 2 (sourceHalf hP.isHermitian *ᵥ y a)‖ ^ 2 =
        (star x ⬝ᵥ ((H a * supportedInverse hP.isHermitian * H a) *ᵥ x)).re -
          2 * (star (y a) ⬝ᵥ (H a *ᵥ x)).re +
          (star (y a) ⬝ᵥ (P *ᵥ y a)).re := by
    rw [norm_sub_sq, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
      gram_inner, gram_inner, gram_inner, hI, hS, hIS]
    have hquad : star (H a *ᵥ x) ⬝ᵥ (supportedInverse hP.isHermitian *ᵥ (H a *ᵥ x)) =
        star x ⬝ᵥ ((H a * supportedInverse hP.isHermitian * H a) *ᵥ x) := by
      rw [Matrix.star_mulVec, (hH a).eq, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hcross : (star (H a *ᵥ x) ⬝ᵥ (supportProjection hP.isHermitian *ᵥ y a)).re =
        (star (y a) ⬝ᵥ (H a *ᵥ x)).re := by
      have he := (supportProjection_isHermitian hP.isHermitian).star_dotProduct_mulVec_comm
        (y a) (H a *ᵥ x)
      rw [Matrix.mulVec_mulVec, (hc a).2] at he
      exact (congrArg Complex.re he).symm.trans (by simp)
    rw [hquad, hcross]
  unfold actualSquareLoss
  rw [← inverseHalf_eq_sqrt hP, ← sourceHalf_eq_sqrt hP]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The signed R uses the actual pair and its actual supported inverse. -/
def actualSignedR {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (H : Fin 2 → Matrix n n ℂ) : Matrix n n ℂ :=
  (∑ a : Fin 2, H a * supportedInverse hP * H a) - P

def outputTest (x y : n → ℂ) : Matrix n n ℂ :=
  realPart (Matrix.vecMulVec x (star y))

def outputPrice (c : ℝ) (x : n → ℂ) (y : Fin 2 → n → ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • ((1 + c) • Matrix.vecMulVec x (star x) +
    ∑ a : Fin 2, Matrix.vecMulVec (y a) (star (y a)))

private theorem trace_output (P : Matrix n n ℂ) (x y : n → ℂ) :
    (Matrix.vecMulVec x (star y) * P).trace = star y ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]

private theorem outputTest_pairing {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x y : n → ℂ) : (outputTest x y * H).trace.re =
      (star y ⬝ᵥ (H *ᵥ x)).re := by
  let V := Matrix.vecMulVec x (star y)
  have he := congrArg Complex.re (Matrix.trace_conjTranspose (V * H))
  simp only [Matrix.conjTranspose_mul, hH.eq, Matrix.trace_mul_comm H Vᴴ,
    Complex.star_def, Complex.conj_re] at he
  unfold outputTest
  rw [realPart_apply_coe, smul_mul_assoc, add_mul, Matrix.trace_smul, Matrix.trace_add]
  simp only [Complex.real_smul, Complex.add_re, Matrix.star_eq_conjTranspose]
  rw [he, trace_output]
  ring

/-- The signed term and PLUS actual square loss give the exact full price
identity. The coefficient c is arbitrary; c=1/4 is the fixed-support
identity. The actual source square, phases and all zero branches remain. -/
theorem signed_plus_square_price {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (H : Fin 2 → Matrix n n ℂ) (hH : ∀ a, (H a).IsHermitian)
    (hsq : (∑ a : Fin 2, H a ^ 2) = P ^ 2)
    (c : ℝ) (x : n → ℂ) (y : Fin 2 → n → ℂ) :
    2 * ((outputPrice c x y * P).trace.re -
      ∑ a : Fin 2, (outputTest x (y a) * H a).trace.re) =
        actualSquareLoss hP.isHermitian H x y +
          (star x ⬝ᵥ ((c • P - actualSignedR hP.isHermitian H) *ᵥ x)).re := by
  rw [actualSquareLoss_expansion hP H hH hsq]
  simp_rw [outputTest_pairing (hH _)]
  unfold outputPrice actualSignedR
  simp only [smul_mul_assoc, Matrix.trace_smul, add_mul, Matrix.trace_add,
    Matrix.sum_mul, Matrix.trace_sum, Complex.real_smul, Complex.add_re,
    map_sum, trace_output, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.sum_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum,
    Complex.sub_re]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rightGramCorner_nonneg {U : Matrix ι ι ℂ} (hU : 0 ≤ U) :
    0 ≤ rightGramCorner (m := Unit) U := by
  have hh : (CFC.sqrt U).IsHermitian := (CFC.sqrt_nonneg U).posSemidef.isHermitian
  have he : (rightGramCorner (m := Unit) (CFC.sqrt U))ᴴ *
      rightGramCorner (m := Unit) (CFC.sqrt U) = rightGramCorner (m := Unit) U := by
    simp only [rightGramCorner, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, hh.eq, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      CFC.sqrt_mul_sqrt_self U hU]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

private theorem plane_modulus {B : Fin 2 → Matrix ι ι ℂ}
    (hB : ∀ a, (B a).IsHermitian) :
    quadraticModulus (blockOriginal 0 B 0) =
      rightGramCorner (m := Unit) (CFC.sqrt (∑ a : Fin 2, B a ^ 2)) := by
  rw [quadraticModulus_blockOriginal 0 hB 0]
  apply CFC.sqrt_unique
  · have hsum : 0 ≤ ∑ a : Fin 2, B a ^ 2 := by
      apply Finset.sum_nonneg
      intro a _
      simpa only [(hB a).eq, pow_two] using
        (Matrix.posSemidef_conjTranspose_mul_self (B a)).nonneg
    have hblocks (a : Fin 2) : hermitianBlock 0 (B a) (fun _ => 0) =
        rightGramCorner (m := Unit) (B a) := by
      ext i j
      cases i <;> cases j <;> simp [hermitianBlock, rightGramCorner, Matrix.fromBlocks]
    simp only [blockSquareSum, Pi.zero_apply, hblocks]
    simp only [rightGramCorner, Matrix.fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero,
      CFC.sqrt_mul_sqrt_self _ hsum]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, pow_two]
  · exact rightGramCorner_nonneg (CFC.sqrt_nonneg _)

private theorem full_plane_price (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    {B : Fin 2 → Matrix ι ι ℂ} (hB : ∀ a, (B a).IsHermitian) :
    (D * quadraticModulus (blockOriginal 0 B 0)).trace.re -
        (∑ a : Fin 2, (E a * hermitianBlock 0 (B a) (fun _ => 0)).trace.re) =
      (D.toBlocks₂₂ * CFC.sqrt (∑ a : Fin 2, B a ^ 2)).trace.re -
        ∑ a : Fin 2, ((E a).toBlocks₂₂ * B a).trace.re := by
  rw [plane_modulus hB]
  simp [rightGramCorner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.toBlocks₂₂, hermitianBlock]

private theorem outputPrice_nonneg {c : ℝ} (hc : -1 ≤ c)
    (x : n → ℂ) (y : Fin 2 → n → ℂ) : 0 ≤ outputPrice c x y := by
  apply smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply add_nonneg
  · exact smul_nonneg (by linarith) (Matrix.posSemidef_vecMulVec_self_star x).nonneg
  · exact Finset.sum_nonneg (fun a _ => (Matrix.posSemidef_vecMulVec_self_star (y a)).nonneg)

/-- The evaluated faithful covariance price contains the entire signed
PLUS-square price of the actual plane original with its OWN modulus and
supported inverse. One positive N is constructed from the SAME T and the
fixed full output price. No sign of the total covariance price is claimed. -/
theorem faithful_signed_covariance_price
    (h : Fin 2 → ℝ) {B : Fin 2 → Matrix ι ι ℂ}
    (hB : ∀ a, (B a).IsHermitian) (F W₀ : Matrix ι (Fin 2) ℂ)
    (μ : ℝ) (T : Matrix ι ι ℂ) (hT : T.PosDef)
    (c : ℝ) (hc : -1 ≤ c) (x : (Unit ⊕ ι) → ℂ)
    (y : Fin 2 → (Unit ⊕ ι) → ℂ)
    (hP : quadraticModulus (blockOriginal h B W₀) =
      Matrix.fromBlocks (fun _ _ : Unit => (μ : ℂ)) 0 0 T)
    (hC : T ^ 2 - (CFC.sqrt (∑ a : Fin 2, B a ^ 2)) ^ 2 = columnCovariance F)
    (hF : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    let D := outputPrice c x y
    let E := fun a => outputTest x (y a)
    let Aplane := blockOriginal 0 B 0
    let Pplane := quadraticModulus Aplane
    let hPplane := quadraticModulus_isHermitian Aplane
    let Hplane := fun a : Fin 2 => hermitianBlock 0 (B a) (fun _ => 0)
    ∃ N : Matrix ι ι ℂ, N.PosSemidef ∧ T * N + N * T = D.toBlocks₂₂ ∧
      fixedBlockPriceValue h B D E F W₀ =
        (actualSquareLoss hPplane Hplane x y +
          (star x ⬝ᵥ ((c • Pplane - actualSignedR hPplane Hplane) *ᵥ x)).re) / 2 +
        (D (Sum.inl ()) (Sum.inl ())).re * μ -
        (∑ a : Fin 2, (E a (Sum.inl ()) (Sum.inl ())).re * h a) +
        (N * (T - CFC.sqrt (∑ a : Fin 2, B a ^ 2)) ^ 2).trace.re +
        (N * columnCovariance F).trace.re -
          2 * fiberSupportValue h B F (testCoupling E) ∧
      (D * quadraticModulus (blockOriginal h B W₀)).trace.re - diagonalTestPairing h B E -
        (N * columnCovariance F).trace.re +
        sInf (massEnergy N (testCoupling E) '' cancellationMassSphere h B W₀) ≤
          fixedBlockPriceValue h B D E F W₀ := by
  dsimp only
  let D := outputPrice c x y
  let E := fun a => outputTest x (y a)
  have hDp : D.toBlocks₂₂.PosSemidef :=
    (outputPrice_nonneg hc x y).posSemidef.submatrix Sum.inr
  obtain ⟨N, hN, he, hvalue⟩ := faithful_covariance_price_decomposition
    h B D E F W₀ μ T (CFC.sqrt (∑ a : Fin 2, B a ^ 2)) hT hDp hP hC
  refine ⟨N, hN, he, ?_, fixed_block_price_ge_same_data_mass h B D E N F W₀ hF h₀⟩
  let Aplane := blockOriginal 0 B 0
  let Hplane := fun a : Fin 2 => hermitianBlock 0 (B a) (fun _ => 0)
  have hHp a : (Hplane a).IsHermitian := hermitianBlock_isHermitian 0 (hB a) _
  have hsum : 0 ≤ blockSquareSum 0 B 0 := by
    apply Finset.sum_nonneg
    intro a _
    simpa only [(hHp a).eq, pow_two] using
      (Matrix.posSemidef_conjTranspose_mul_self (Hplane a)).nonneg
  have hsq : (∑ a : Fin 2, Hplane a ^ 2) = quadraticModulus Aplane ^ 2 := by
    change blockSquareSum 0 B 0 = _
    rw [quadraticModulus_blockOriginal 0 hB, CFC.sq_sqrt _ hsum]
  have hs := signed_plus_square_price (CFC.sqrt_nonneg _).posSemidef Hplane hHp hsq c x y
  have hp := full_plane_price D E hB
  change 2 * ((D * quadraticModulus Aplane).trace.re -
    ∑ a : Fin 2, (E a * Hplane a).trace.re) = _ at hs
  rw [hvalue]
  rw [← hp]
  linarith

end D5.S3.Quantum.Matrix.QuadraticModulus
