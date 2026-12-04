/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/SupportedSource
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/SupportedSource
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Actual Hermitian square equations give both supported kernelcrosses and canonical factors. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.CompatibleFiber

/-!
# Supported canonical factors of an actual square equation

The inverse is defined spectrally and is zero on the kernel. Both kernel
crosses are obtained from the SAME Hermitian square sum before the inverse
is used in the canonical source identities.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The genuine spectral supported inverse, with inverse zero on zero. -/
def supportedInverse {P : Matrix n n ℂ} (hP : P.IsHermitian) : Matrix n n ℂ :=
  hP.cfc (fun t => t⁻¹)

/-- The spectral range projection, including a possibly nontrivial kernel. -/
def supportProjection {P : Matrix n n ℂ} (hP : P.IsHermitian) : Matrix n n ℂ :=
  hP.cfc (fun t => if t = 0 then 0 else 1)

private theorem supportedInverse_isHermitian {P : Matrix n n ℂ}
    (hP : P.IsHermitian) : (supportedInverse hP).IsHermitian := by
  rw [supportedInverse, ← hP.cfc_eq]
  exact cfc_predicate _ _

private theorem supportProjection_isHermitian {P : Matrix n n ℂ}
    (hP : P.IsHermitian) : (supportProjection hP).IsHermitian := by
  rw [supportProjection, ← hP.cfc_eq]
  exact cfc_predicate _ _

private theorem inverse_mul_source {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    supportedInverse hP * P = supportProjection hP := by
  conv_lhs => rhs; rw [hP.spectral_theorem]
  unfold supportedInverse supportProjection Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : hP.eigenvalues i = 0 <;> simp [Function.comp_def, hi]

private theorem source_mul_inverse {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    P * supportedInverse hP = supportProjection hP := by
  have he := congrArg Matrix.conjTranspose (inverse_mul_source hP)
  simpa only [Matrix.conjTranspose_mul, hP.eq,
    (supportedInverse_isHermitian hP).eq,
    (supportProjection_isHermitian hP).eq] using he

private theorem source_mul_support {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    P * supportProjection hP = P := by
  conv_lhs => lhs; rw [hP.spectral_theorem]
  conv_rhs => rw [hP.spectral_theorem]
  unfold supportProjection Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : hP.eigenvalues i = 0 <;> simp [Function.comp_def, hi]

private theorem support_mul_source {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    supportProjection hP * P = P := by
  have he := congrArg Matrix.conjTranspose (source_mul_support hP)
  simpa only [Matrix.conjTranspose_mul, hP.eq,
    (supportProjection_isHermitian hP).eq] using he

private theorem inverse_mul_support {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    supportedInverse hP * supportProjection hP = supportedInverse hP := by
  unfold supportedInverse supportProjection Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : hP.eigenvalues i = 0 <;> simp [Function.comp_def, hi]

private theorem support_mul_inverse {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    supportProjection hP * supportedInverse hP = supportedInverse hP := by
  have he := congrArg Matrix.conjTranspose (inverse_mul_support hP)
  simpa only [Matrix.conjTranspose_mul,
    (supportedInverse_isHermitian hP).eq,
    (supportProjection_isHermitian hP).eq] using he

private theorem supportProjection_idempotent {P : Matrix n n ℂ}
    (hP : P.IsHermitian) : supportProjection hP * supportProjection hP =
      supportProjection hP := by
  calc
    _ = (supportedInverse hP * P) * supportProjection hP := by
      rw [inverse_mul_source hP]
    _ = supportedInverse hP * (P * supportProjection hP) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [source_mul_support hP, inverse_mul_source hP]

/-- Both actual kernel crosses vanish before taking any supported inverse.
The Hermitian square sum supplies the positive joint Gram identity. -/
theorem actual_source_support_crosses
    {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (H : Fin 2 → Matrix n n ℂ) (hH : ∀ a, (H a).IsHermitian)
    (hsq : (∑ a : Fin 2, H a ^ 2) = P ^ 2) :
    ∀ a, H a * supportProjection hP = H a ∧
      supportProjection hP * H a = H a := by
  let Z := 1 - supportProjection hP
  have hZ : Zᴴ = Z := by simp only [Z, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (supportProjection_isHermitian hP).eq]
  have hPZ : P * Z = 0 := by
    simp only [Z, mul_sub, mul_one, source_mul_support hP, sub_self]
  have hsum : (∑ a : Fin 2, (H a * Z)ᴴ * (H a * Z)) = 0 := by
    calc
      _ = Z * (∑ a : Fin 2, H a ^ 2) * Z := by
        simp only [Matrix.conjTranspose_mul, hZ, (hH _).eq,
          Matrix.sum_mul, Matrix.mul_sum, pow_two, Matrix.mul_assoc]
      _ = Z * P ^ 2 * Z := by rw [hsq]
      _ = 0 := by rw [pow_two, Matrix.mul_assoc, Matrix.mul_assoc, hPZ,
        mul_zero, mul_zero]
  have hpos (a : Fin 2) : 0 ≤ (H a * Z)ᴴ * (H a * Z) := by
    simpa only [Matrix.star_eq_conjTranspose] using star_mul_self_nonneg (H a * Z)
  have hz (a : Fin 2) : H a * Z = 0 := by
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hpos a)).mp hsum a
      (Finset.mem_univ a)
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [hp, Matrix.trace_zero])
  intro a
  have hr : H a * supportProjection hP = H a := by
    have he := hz a
    dsimp [Z] at he
    rw [mul_sub, mul_one, sub_eq_zero] at he
    exact he.symm
  refine ⟨hr, ?_⟩
  have he := congrArg Matrix.conjTranspose hr
  simpa only [Matrix.conjTranspose_mul, (hH a).eq,
    (supportProjection_isHermitian hP).eq] using he

/-- The canonical tuple is fixed by the actual source and the genuine
supported inverse. Both Hermiticity product constraints and stacked Gram
normalization hold, including singular and zero P. -/
theorem actual_canonical_source_identities
    {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (H : Fin 2 → Matrix n n ℂ) (hH : ∀ a, (H a).IsHermitian)
    (hsq : (∑ a : Fin 2, H a ^ 2) = P ^ 2) :
    let V := fun a => H a * supportedInverse hP
    (∀ a, supportProjection hP * V a = V a ∧
      V a * supportProjection hP = V a ∧
      V a * P = H a ∧ P * (V a)ᴴ = H a) ∧
      (∑ a : Fin 2, (V a)ᴴ * V a) = supportProjection hP := by
  dsimp only
  have hc := actual_source_support_crosses hP H hH hsq
  constructor
  · intro a
    constructor
    · rw [← Matrix.mul_assoc, (hc a).2]
    constructor
    · rw [Matrix.mul_assoc, inverse_mul_support hP]
    constructor
    · rw [Matrix.mul_assoc, inverse_mul_source hP, (hc a).1]
    · rw [Matrix.conjTranspose_mul, (hH a).eq,
        (supportedInverse_isHermitian hP).eq, ← Matrix.mul_assoc,
        source_mul_inverse hP, (hc a).2]
  · calc
      _ = supportedInverse hP * (∑ a : Fin 2, H a ^ 2) * supportedInverse hP := by
        simp only [Matrix.conjTranspose_mul, (hH _).eq,
          (supportedInverse_isHermitian hP).eq, Matrix.sum_mul,
          Matrix.mul_sum, pow_two, Matrix.mul_assoc]
      _ = supportedInverse hP * P ^ 2 * supportedInverse hP := by rw [hsq]
      _ = supportProjection hP := by
        rw [pow_two, ← Matrix.mul_assoc, inverse_mul_source hP,
          Matrix.mul_assoc, source_mul_inverse hP, supportProjection_idempotent hP]

end D5.S3.Quantum.Matrix.QuadraticModulus
