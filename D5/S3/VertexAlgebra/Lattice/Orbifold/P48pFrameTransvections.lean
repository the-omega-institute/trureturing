/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48pFrameTransvections
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/P48pFrameTransvections
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The signed P48p transvections lift to integral isometries with a rank-sixteen cubic. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameProjectiveAction
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameTransvectionDivisibility
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFixedRankCertificate

/-! The signed transvections act in the catalogue basis by `P * S * F / 12`,
where `F` is the frame matrix and `P` records the Gram pairings with its rows. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSymmetricCommutantCertificate

open scoped Matrix
open P48pSyndromeFrame (p48pGram p48pFrameRows)

/- The frame-coordinate signed maps lift to integral maps in the catalogue
   basis.  The divisor is part of the exact reconstruction formula. -/
def catalogueFrameMap (O : Matrix (Fin 48) (Fin 48) ℤ) (n : ℤ) :
    Matrix (Fin 48) (Fin 48) ℤ :=
  fun i j =>
    (p48pGram * p48pFrameRowsᵀ * O * p48pFrameRows) i j / (12 * n)

def tCatalogueMap : Matrix (Fin 48) (Fin 48) ℤ :=
  catalogueFrameMap tFrameMatrix 1

def uCatalogueMap : Matrix (Fin 48) (Fin 48) ℤ :=
  catalogueFrameMap uFrameMatrix 1

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSymmetricCommutantCertificate

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameCubicRank

open scoped Matrix
open P48pSymmetricCommutantCertificate (signedFrameMatrix tFrameMatrix uFrameMatrix)
open private tIndex tSign uIndex uSign from D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameData
open private signed_mul_apply from D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameTransvectionDivisibility
open private sumOfFn_eq orderThree_fixedRank_eq_trace_sum from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFixedRankCertificate

private abbrev FrameMatrix (R : Type*) := Matrix (Fin 48) (Fin 48) R

/-- The signed product in the catalogue's row convention. -/
def A : Matrix (Fin 48) (Fin 48) ℤ := -tFrameMatrix * uFrameMatrix

private def aIndex (i : Fin 48) : Fin 48 := uIndex (tIndex i)
private def aSign (i : Fin 48) : ℤ := -tSign i * uSign (tIndex i)
private def aIndex2 (i : Fin 48) : Fin 48 := aIndex (aIndex i)
private def aSign2 (i : Fin 48) : ℤ := aSign i * aSign (aIndex i)

private theorem signed_mul (p q : Fin 48 → Fin 48) (s t : Fin 48 → ℤ) :
    signedFrameMatrix p s * signedFrameMatrix q t =
      signedFrameMatrix (fun i => q (p i)) (fun i => s i * t (p i)) := by
  apply Matrix.ext
  intro i j
  rw [signed_mul_apply]
  by_cases h : q (p i) = j <;> simp [signedFrameMatrix, h]

private theorem A_eq_signed : A = signedFrameMatrix aIndex aSign := by
  rw [A, neg_mul, tFrameMatrix, uFrameMatrix, signed_mul]
  apply Matrix.ext
  intro i j
  change -(if aIndex i = j then tSign i * uSign (tIndex i) else 0) =
    (if aIndex i = j then aSign i else 0)
  by_cases h : aIndex i = j <;> simp [h, aSign, neg_mul]

private theorem A_sq_eq_signed : A ^ 2 = signedFrameMatrix aIndex2 aSign2 := by
  rw [pow_two, A_eq_signed, signed_mul]
  rfl

private theorem aIndex_cube (i : Fin 48) : aIndex (aIndex2 i) = i := by
  fin_cases i <;> decide +kernel

private theorem aSign_cube (i : Fin 48) : aSign2 i * aSign (aIndex2 i) = 1 := by
  fin_cases i <;> decide +kernel

private theorem A_cube : A ^ 3 = 1 := by
  rw [pow_succ, A_sq_eq_signed, A_eq_signed, signed_mul]
  apply Matrix.ext
  intro i j
  change (if aIndex (aIndex2 i) = j then aSign2 i * aSign (aIndex2 i) else 0) =
    (1 : FrameMatrix ℤ) i j
  rw [aIndex_cube, aSign_cube, Matrix.one_apply]

private theorem trace_A : A.trace = 0 := by
  rw [A_eq_signed, Matrix.trace, ← sumOfFn_eq]
  decide +kernel

private theorem trace_A_sq : (A ^ 2).trace = 0 := by
  rw [A_sq_eq_signed, Matrix.trace, ← sumOfFn_eq]
  decide +kernel

/-- The rational form of the signed product. -/
def ARat : Matrix (Fin 48) (Fin 48) ℚ := (Int.castRingHom ℚ).mapMatrix A

private theorem trace_ratCast_of_zero (M : FrameMatrix ℤ) (h : M.trace = 0) :
    ((Int.castRingHom ℚ).mapMatrix M).trace = 0 := by
  change (M.map (Int.castRingHom ℚ)).trace = 0
  rw [← AddMonoidHom.map_trace (Int.castRingHom ℚ), h, map_zero]

/-- The column-coordinate realization of `x ↦ xM` after extending scalars. -/
noncomputable def rowAction (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 48) (Fin 48) ℚ) : Module.End K (Fin 48 → K) :=
  ((Mᵀ).map (Rat.castHom K)).toLin'

private theorem rowAction_cube_and_fixedRank16 (K : Type*) [Field K] [CharZero K]
    (M : FrameMatrix ℚ) (hCube : M ^ 3 = 1)
    (hTrace : M.trace = 0) (hTraceSquare : (M ^ 2).trace = 0) :
    (rowAction K M) ^ 3 = 1 ∧ Module.finrank K (LinearMap.ker (rowAction K M - 1)) = 16 := by
  have hTransCube : (Mᵀ) ^ 3 = 1 := by
    rw [← Matrix.transpose_pow, hCube, Matrix.transpose_one]
  have hActionCube : (rowAction K M) ^ 3 = 1 := by
    change (((Rat.castHom K).mapMatrix (Mᵀ)).toLin') ^ 3 = 1
    rw [← Matrix.toLin'_pow, ← map_pow, hTransCube, map_one, Matrix.toLin'_one,
      ← Module.End.one_eq_id]
  have hActionTrace : LinearMap.trace K (Fin 48 → K) (rowAction K M) = 0 := by
    rw [rowAction, Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace (Rat.castHom K),
      Matrix.trace_transpose, hTrace, map_zero]
  have hActionTraceSquare : LinearMap.trace K (Fin 48 → K) ((rowAction K M) ^ 2) = 0 := by
    rw [rowAction, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, ← Matrix.map_pow,
      ← AddMonoidHom.map_trace (Rat.castHom K), ← Matrix.transpose_pow,
      Matrix.trace_transpose, hTraceSquare, map_zero]
  refine ⟨hActionCube, (Nat.cast_inj (R := K)).mp ?_⟩
  have hDim : Module.finrank K (Fin 48 → K) = 48 := by simp
  rw [orderThree_fixedRank_eq_trace_sum (rowAction K M) hActionCube,
    hDim, hActionTrace, hActionTraceSquare]
  norm_num

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameCubicRank

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameLatticeAction

open scoped Matrix
open P48pSyndromeFrame
  (p48pFrameRows p48pGram p48pPairingFrame p48pPairingFrame_eq p48pFrameRows_orthogonal)
open P48pSymmetricCommutantCertificate
  (signedFrameMatrix tFrameMatrix uFrameMatrix catalogueFrameMap tCatalogueMap uCatalogueMap)
open P48pFrameProjectiveAction
  (SL23 t u frameAction frameAction_t frameAction_u frameAction_injective generators_generate)
open P48pFrameCubicRank (ARat rowAction A_cube trace_A trace_A_sq
  trace_ratCast_of_zero rowAction_cube_and_fixedRank16)
open private tIndex tSign uIndex uSign from D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameData
open private signed_mul_apply tIndex_injective uIndex_injective tSign_sq uSign_sq from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameTransvectionDivisibility

abbrev RationalMatrix := Matrix (Fin 48) (Fin 48) ℚ

local notation "F" => p48pFrameRows
local notation "G" => p48pGram
local notation "P" => p48pPairingFrame

theorem frame_mul_pairing : F * P = (12 : ℤ) • 1 := by
  rw [p48pPairingFrame_eq, ← Matrix.mul_assoc, p48pFrameRows_orthogonal]

private theorem scaled_reconstruction (M : CatalogueMatrix) (n : ℤ)
    (h : ∀ i j, (12 * n) ∣ (P * M * F) i j) :
    (12 * n) • catalogueFrameMap M n = P * M * F := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply, zsmul_eq_mul, catalogueFrameMap, ← p48pPairingFrame_eq]
  exact Int.mul_ediv_cancel_of_dvd (h i j)

private theorem scaled_intertwiner (M : CatalogueMatrix) (n : ℤ)
    (h : ∀ i j, (12 * n) ∣ (P * M * F) i j) :
    n • (F * catalogueFrameMap M n) = M * F := by
  have hscaled : (12 : ℤ) • (n • (F * catalogueFrameMap M n)) =
      (12 : ℤ) • (M * F) := calc
    _ = F * ((12 * n) • catalogueFrameMap M n) := by
      rw [Matrix.mul_smul, smul_smul]
    _ = (F * P) * (M * F) := by
      rw [scaled_reconstruction M n h]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [frame_mul_pairing, Matrix.smul_mul, Matrix.one_mul]
  apply Matrix.ext
  intro i j
  have hentry := congrArg (fun A : CatalogueMatrix => A i j) hscaled
  change ((12 : ℤ) • (n • (F * catalogueFrameMap M n))) i j = ((12 : ℤ) • (M * F)) i j
    at hentry
  simp only [Matrix.smul_apply] at hentry ⊢
  exact mul_left_cancel₀ (by decide : (12 : ℤ) ≠ 0) hentry

theorem t_intertwines : F * tCatalogueMap = tFrameMatrix * F := by
  simpa only [one_smul, tCatalogueMap] using
    scaled_intertwiner tFrameMatrix 1 (fun i j => by simpa using t_reconstruction_dvd i j)

theorem u_intertwines : F * uCatalogueMap = uFrameMatrix * F := by
  simpa only [one_smul, uCatalogueMap] using
    scaled_intertwiner uFrameMatrix 1 (fun i j => by simpa using u_reconstruction_dvd i j)

/-- Entrywise extension of catalogue matrices to rational coefficients. -/
abbrev toRational : CatalogueMatrix →+* RationalMatrix := (Int.castRingHom ℚ).mapMatrix

private theorem toRational_smul (n : ℤ) (A : CatalogueMatrix) :
    toRational (n • A) = (n : ℚ) • toRational A :=
  by rw [map_zsmul, Int.cast_smul_eq_zsmul]

private theorem toRational_transpose (A : CatalogueMatrix) :
    toRational (Aᵀ) = (toRational A)ᵀ := rfl

private theorem toRational_injective : Function.Injective toRational :=
  Matrix.map_injective Int.cast_injective

private def frameInverse : RationalMatrix := (1 / 12 : ℚ) • toRational P

private theorem frame_mul_inverse : toRational F * frameInverse = 1 := by
  have h : toRational F * toRational P = (12 : ℚ) • 1 := by
    simpa only [map_mul, toRational_smul, Int.cast_ofNat, map_one] using
      congrArg toRational frame_mul_pairing
  rw [frameInverse, Matrix.mul_smul, h, smul_smul]
  norm_num

private theorem inverse_mul_frame : frameInverse * toRational F = 1 :=
  mul_eq_one_comm.mp frame_mul_inverse

private theorem preserves_gram_of_intertwines {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {frame gram A S inv : Matrix ι ι R} {c : R}
    (hInv : inv * frame = 1) (hGram : frame * gram * frameᵀ = c • 1)
    (h : frame * A = S * frame) (hS : S * Sᵀ = 1) :
    A * gram * Aᵀ = gram := by
  have hInvT : frameᵀ * invᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hInv
  have hGram' : frame * (A * gram * Aᵀ) * frameᵀ = frame * gram * frameᵀ := calc
    _ = (frame * A) * gram * (frame * A)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = S * (frame * gram * frameᵀ) * Sᵀ := by
      rw [h]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hGram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS]
  calc
    A * gram * Aᵀ = (inv * frame) * (A * gram * Aᵀ) * (frameᵀ * invᵀ) := by
      rw [hInv, hInvT, Matrix.one_mul, Matrix.mul_one]
    _ = inv * (frame * (A * gram * Aᵀ) * frameᵀ) * invᵀ := by
      simp only [Matrix.mul_assoc]
    _ = (inv * frame) * gram * (frameᵀ * invᵀ) := by
      rw [hGram']
      simp only [Matrix.mul_assoc]
    _ = gram := by rw [hInv, hInvT, Matrix.one_mul, Matrix.mul_one]

private theorem catalogue_isometry_of_intertwines {A : CatalogueMatrix} {S : RationalMatrix}
    (h : toRational F * toRational A = S * toRational F) (hS : S * Sᵀ = 1) :
    A * G * Aᵀ = G := by
  have hGram : toRational F * toRational G * (toRational F)ᵀ = (12 : ℚ) • 1 := by
    simpa only [map_mul, toRational_transpose, toRational_smul, Int.cast_ofNat, map_one] using
      congrArg toRational p48pFrameRows_orthogonal
  apply toRational_injective
  simpa only [map_mul, toRational_transpose] using
    preserves_gram_of_intertwines inverse_mul_frame hGram h hS

private theorem catalogue_isometry_of_integral_intertwines {A S : CatalogueMatrix}
    (h : F * A = S * F) (hS : S * Sᵀ = 1) :
    A * G * Aᵀ = G := by
  apply catalogue_isometry_of_intertwines (S := toRational S)
  · simpa only [map_mul] using congrArg toRational h
  · simpa only [map_mul, toRational_transpose, map_one] using congrArg toRational hS

/-- Change of basis from frame coordinates to catalogue coordinates for row actions. -/
def frameConjugate : RationalMatrix →* RationalMatrix where
  toFun O := frameInverse * O * toRational F
  map_one' := by
    change frameInverse * 1 * toRational F = 1
    rw [mul_one, inverse_mul_frame]
  map_mul' O Q := by
    change frameInverse * (O * Q) * toRational F =
      (frameInverse * O * toRational F) * (frameInverse * Q * toRational F)
    calc
      _ = frameInverse * (O * (toRational F * frameInverse) * Q) * toRational F := by
        rw [frame_mul_inverse, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem frameConjugate_apply (O : RationalMatrix) :
    frameConjugate O = (1 / 12 : ℚ) • (toRational P * O * toRational F) := by
  change ((1 / 12 : ℚ) • toRational P) * O * toRational F = _
  simp only [Matrix.smul_mul]

theorem eq_frameConjugate_iff (L O : RationalMatrix) :
    L = frameConjugate O ↔ toRational F * L = O * toRational F := by
  constructor
  · rintro rfl
    change toRational F * (frameInverse * O * toRational F) = _
    simp only [← Matrix.mul_assoc, frame_mul_inverse, one_mul]
  · intro h
    calc
      L = frameInverse * (toRational F * L) := by
        rw [← Matrix.mul_assoc, inverse_mul_frame, one_mul]
      _ = frameConjugate O := by
        change frameInverse * (toRational F * L) = frameInverse * O * toRational F
        rw [h, Matrix.mul_assoc]

private theorem frameConjugate_injective : Function.Injective frameConjugate := by
  intro O Q h
  have hO := (eq_frameConjugate_iff (frameConjugate O) O).1 rfl
  have hQ := (eq_frameConjugate_iff (frameConjugate Q) Q).1 rfl
  rw [h] at hO
  have heq := congrArg (fun X => X * frameInverse) (hO.symm.trans hQ)
  simpa only [Matrix.mul_assoc, frame_mul_inverse, mul_one] using heq

/-- The integral invertible matrices preserving the catalogue Gram form on rows. -/
def catalogueIsometries : Subgroup CatalogueMatrixˣ where
  carrier := {A | (A : CatalogueMatrix) * G * (A : CatalogueMatrix)ᵀ = G}
  one_mem' := by
    change (1 : CatalogueMatrix) * G * (1 : CatalogueMatrix)ᵀ = G
    rw [Matrix.transpose_one, one_mul, mul_one]
  mul_mem' {A B} hA hB := by
    change (A : CatalogueMatrix) * G * (A : CatalogueMatrix)ᵀ = G at hA
    change (B : CatalogueMatrix) * G * (B : CatalogueMatrix)ᵀ = G at hB
    change ((A : CatalogueMatrix) * (B : CatalogueMatrix)) * G *
      ((A : CatalogueMatrix) * (B : CatalogueMatrix))ᵀ = G
    rw [Matrix.transpose_mul]
    calc
      _ = (A : CatalogueMatrix) * ((B : CatalogueMatrix) * G * (B : CatalogueMatrix)ᵀ) *
          (A : CatalogueMatrix)ᵀ := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hB, hA]
  inv_mem' {A} hA := by
    change (A : CatalogueMatrix) * G * (A : CatalogueMatrix)ᵀ = G at hA
    change (↑A⁻¹ : CatalogueMatrix) * G * (↑A⁻¹ : CatalogueMatrix)ᵀ = G
    have hInv : (↑A⁻¹ : CatalogueMatrix) * (A : CatalogueMatrix) = 1 := A.inv_val
    calc
      _ = (↑A⁻¹ : CatalogueMatrix) * ((A : CatalogueMatrix) * G * (A : CatalogueMatrix)ᵀ) *
          (↑A⁻¹ : CatalogueMatrix)ᵀ := by rw [hA]
      _ = ((↑A⁻¹ : CatalogueMatrix) * (A : CatalogueMatrix)) * G *
          ((↑A⁻¹ : CatalogueMatrix) * (A : CatalogueMatrix))ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = G := by rw [hInv, Matrix.transpose_one, one_mul, mul_one]

/-- The underlying catalogue matrix of a Gram isometry. -/
def isometryMatrix : catalogueIsometries →* CatalogueMatrix :=
  (Units.coeHom CatalogueMatrix).comp catalogueIsometries.subtype

theorem isometryMatrix_preserves_gram (A : catalogueIsometries) :
    isometryMatrix A * G * (isometryMatrix A)ᵀ = G := A.property

private theorem gram_det_ne_zero : Matrix.det G ≠ 0 := by
  intro hz
  have h := congrArg (fun M : CatalogueMatrix => Matrix.det M) p48pFrameRows_orthogonal
  change Matrix.det (F * G * Fᵀ) = Matrix.det ((12 : ℤ) • (1 : CatalogueMatrix)) at h
  rw [Matrix.det_mul, Matrix.det_mul, hz, mul_zero, zero_mul, Matrix.det_smul, Matrix.det_one,
    mul_one] at h
  exact (pow_ne_zero _ (by decide : (12 : ℤ) ≠ 0)) h.symm

private theorem isUnit_of_preserves_gram (A : CatalogueMatrix) (hA : A * G * Aᵀ = G) :
    IsUnit A := by
  have hdet := congrArg Matrix.det hA
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  have hprod : Matrix.det G * (A.det * A.det) = Matrix.det G * 1 := by
    rw [← mul_assoc, mul_comm (Matrix.det G) A.det, hdet, mul_one]
  have hone := mul_left_cancel₀ gram_det_ne_zero hprod
  exact (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_exists_inv.2 ⟨A.det, hone⟩)

private noncomputable def asCatalogueIsometry
    (A : CatalogueMatrix) (hA : A * G * Aᵀ = G) : catalogueIsometries :=
  ⟨(isUnit_of_preserves_gram A hA).unit, by
    change (↑(isUnit_of_preserves_gram A hA).unit : CatalogueMatrix) * G *
      (↑(isUnit_of_preserves_gram A hA).unit : CatalogueMatrix)ᵀ = G
    rw [IsUnit.unit_spec, hA]⟩

private theorem asCatalogueIsometry_matrix (A : CatalogueMatrix) (hA : A * G * Aᵀ = G) :
    isometryMatrix (asCatalogueIsometry A hA) = A :=
  (isUnit_of_preserves_gram A hA).unit_spec

private theorem isometryMatrix_injective : Function.Injective isometryMatrix :=
  fun _ _ h => Subtype.ext (Units.ext h)

private def catalogueEmbedding : catalogueIsometries →* RationalMatrixˣ :=
  (toRational.toMonoidHom.comp isometryMatrix).toHomUnits

private theorem catalogueEmbedding_injective : Function.Injective catalogueEmbedding := by
  intro A B h
  apply isometryMatrix_injective
  apply toRational_injective
  exact congrArg (fun X : RationalMatrixˣ => (X : RationalMatrix)) h

private def rationalAction : SL23 →* RationalMatrixˣ :=
  (frameConjugate.comp (toRational.toMonoidHom.comp frameAction)).toHomUnits

private theorem generator_lifts (g : SL23) (A : CatalogueMatrix)
    (hA : A * G * Aᵀ = G) (h : F * A = frameAction g * F) :
    rationalAction g ∈ catalogueEmbedding.range := by
  refine ⟨asCatalogueIsometry A hA, Units.ext ?_⟩
  change toRational (isometryMatrix (asCatalogueIsometry A hA)) =
    frameConjugate (toRational (frameAction g))
  rw [asCatalogueIsometry_matrix]
  apply (eq_frameConjugate_iff _ _).2
  simpa only [map_mul] using congrArg toRational h

private theorem signed_mul_transpose (index : Fin 48 → Fin 48) (sign : Fin 48 → ℤ)
    (hinj : Function.Injective index) (hsign : ∀ i, sign i * sign i = 1) :
    signedFrameMatrix index sign * (signedFrameMatrix index sign)ᵀ = 1 := by
  apply Matrix.ext
  intro i j
  rw [signed_mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [signedFrameMatrix, hsign]
  · have hindex : index j ≠ index i := fun h => hij (hinj h.symm)
    simp [signedFrameMatrix, hij, hindex]

theorem _root_.D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSymmetricCommutantCertificate.tCatalogueMap_isometry :
    tCatalogueMap * p48pGram * tCatalogueMapᵀ = p48pGram := by
  apply catalogue_isometry_of_integral_intertwines t_intertwines
  rw [tFrameMatrix]
  exact signed_mul_transpose tIndex tSign tIndex_injective tSign_sq

theorem _root_.D5.S3.VertexAlgebra.Lattice.Orbifold.P48pSymmetricCommutantCertificate.uCatalogueMap_isometry :
    uCatalogueMap * p48pGram * uCatalogueMapᵀ = p48pGram := by
  apply catalogue_isometry_of_integral_intertwines u_intertwines
  rw [uFrameMatrix]
  exact signed_mul_transpose uIndex uSign uIndex_injective uSign_sq

open P48pSymmetricCommutantCertificate (tCatalogueMap_isometry uCatalogueMap_isometry)

private theorem all_lift (g : SL23) : rationalAction g ∈ catalogueEmbedding.range := by
  have hclosure : Subgroup.closure ({t, u} : Set SL23) ≤
      catalogueEmbedding.range.comap rationalAction := by
    rw [Subgroup.closure_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · apply generator_lifts t tCatalogueMap tCatalogueMap_isometry
      rw [frameAction_t]
      exact t_intertwines
    · apply generator_lifts u uCatalogueMap uCatalogueMap_isometry
      rw [frameAction_u]
      exact u_intertwines
  rw [generators_generate] at hclosure
  exact hclosure (show g ∈ (⊤ : Subgroup SL23) from Subgroup.mem_top g)

/-- The actual signed SL(2,23) action in the integral catalogue basis. -/
noncomputable def catalogueAction : SL23 →* catalogueIsometries :=
  (MonoidHom.ofInjective catalogueEmbedding_injective).symm.toMonoidHom.comp
    (rationalAction.codRestrict catalogueEmbedding.range all_lift)

theorem catalogueAction_eq_conjugate (g : SL23) :
    toRational (isometryMatrix (catalogueAction g)) =
      frameConjugate (toRational (frameAction g)) := by
  have h := MonoidHom.apply_ofInjective_symm catalogueEmbedding_injective
    (⟨rationalAction g, all_lift g⟩ : catalogueEmbedding.range)
  exact congrArg (fun X : RationalMatrixˣ => (X : RationalMatrix)) h

theorem catalogueAction_intertwines (g : SL23) :
    F * isometryMatrix (catalogueAction g) = frameAction g * F := by
  apply toRational_injective
  simp only [map_mul]
  exact (eq_frameConjugate_iff _ _).1 (catalogueAction_eq_conjugate g)

theorem catalogueAction_injective : Function.Injective catalogueAction := by
  intro g h heq
  apply frameAction_injective
  apply toRational_injective
  apply frameConjugate_injective
  rw [← catalogueAction_eq_conjugate g, ← catalogueAction_eq_conjugate h, heq]

theorem catalogueAction_t : isometryMatrix (catalogueAction t) = tCatalogueMap := by
  apply toRational_injective
  rw [catalogueAction_eq_conjugate, frameAction_t]
  symm
  exact (eq_frameConjugate_iff _ _).2 (by
    simpa only [map_mul] using congrArg toRational t_intertwines)

theorem catalogueAction_u : isometryMatrix (catalogueAction u) = uCatalogueMap := by
  apply toRational_injective
  rw [catalogueAction_eq_conjugate, frameAction_u]
  symm
  exact (eq_frameConjugate_iff _ _).2 (by
    simpa only [map_mul] using congrArg toRational u_intertwines)

private abbrev extendScalars (K : Type*) [Field K] [CharZero K] :
    RationalMatrix →+* Matrix (Fin 48) (Fin 48) K := (Rat.castHom K).mapMatrix

private def frameCoordinatesToCatalogue (K : Type*) [Field K] [CharZero K] :
    (Fin 48 → K) ≃ₗ[K] (Fin 48 → K) :=
  Matrix.toLinearEquivRight'OfInv
    (M := extendScalars K frameInverse) (M' := extendScalars K (toRational F))
    (by simpa only [map_mul, map_one] using congrArg (extendScalars K) inverse_mul_frame)
    (by simpa only [map_mul, map_one] using congrArg (extendScalars K) frame_mul_inverse)

private theorem rowAction_apply (K : Type*) [Field K] [CharZero K]
    (M : RationalMatrix) (x : Fin 48 → K) :
    rowAction K M x = x ᵥ* extendScalars K M := by
  change (extendScalars K M)ᵀ *ᵥ x = x ᵥ* extendScalars K M
  exact Matrix.mulVec_transpose _ _

private theorem fixedRank_conjugate (K : Type*) [Field K] [CharZero K]
    {O L : RationalMatrix} (h : L = frameConjugate O) :
    Module.finrank K (LinearMap.ker (rowAction K L - 1)) =
      Module.finrank K (LinearMap.ker (rowAction K O - 1)) := by
  let e := frameCoordinatesToCatalogue K
  let FK := extendScalars K (toRational F)
  have hFL : FK * extendScalars K L = extendScalars K O * FK := by
    simpa only [map_mul] using congrArg (extendScalars K) ((eq_frameConjugate_iff L O).1 h)
  have he (x : Fin 48 → K) : e (rowAction K O x) = rowAction K L (e x) := by
    simp only [rowAction_apply]
    change (x ᵥ* extendScalars K O) ᵥ* FK = (x ᵥ* FK) ᵥ* extendScalars K L
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hFL]
  have hker : (LinearMap.ker (rowAction K O - 1)).map
      (e : (Fin 48 → K) →ₗ[K] (Fin 48 → K)) = LinearMap.ker (rowAction K L - 1) := by
    apply Submodule.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ← he, e.injective.eq_iff]
  rw [← hker, LinearEquiv.finrank_map_eq]

/-- The square of the product of the two signed transvections acts on the
P48p catalogue lattice with order three and fixed rank sixteen. -/
theorem catalogueAction_tu_sq_order_and_fixedRank16 (K : Type*) [Field K] [CharZero K] :
    orderOf (catalogueAction ((t * u) ^ 2)) = 3 ∧
      Module.finrank K (LinearMap.ker
        (rowAction K (toRational (isometryMatrix (catalogueAction ((t * u) ^ 2)))) - 1)) =
        16 := by
  have hFrame : frameAction ((t * u) ^ 2) = P48pFrameCubicRank.A ^ 2 := by
    rw [map_pow, map_mul, frameAction_t, frameAction_u,
      P48pFrameCubicRank.A, neg_mul, pow_two, pow_two, neg_mul_neg]
  have hCatalogue :
      toRational (isometryMatrix (catalogueAction ((t * u) ^ 2))) =
        frameConjugate (ARat ^ 2) := by
    rw [catalogueAction_eq_conjugate, hFrame, map_pow]
    rfl
  have hCube : ARat ^ 3 = 1 := by
    change (toRational P48pFrameCubicRank.A) ^ 3 = 1
    rw [← map_pow, A_cube, map_one]
  have hSqCube : (ARat ^ 2) ^ 3 = 1 := by
    rw [pow_right_comm, hCube, one_pow]
  have hTrace : (ARat ^ 2).trace = 0 := by
    simpa only [map_pow, ARat] using trace_ratCast_of_zero _ trace_A_sq
  have hTraceSq : ((ARat ^ 2) ^ 2).trace = 0 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hCube, one_mul]
    exact trace_ratCast_of_zero _ trace_A
  refine ⟨?_, (fixedRank_conjugate K hCatalogue).trans
    (rowAction_cube_and_fixedRank16 K _ hSqCube hTrace hTraceSq).2⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply isometryMatrix_injective
    apply toRational_injective
    rw [map_pow isometryMatrix, map_pow toRational, hCatalogue, ← map_pow frameConjugate,
      hSqCube, map_one frameConjugate, map_one isometryMatrix, map_one toRational]
  · intro h
    have hOne : ARat ^ 2 = 1 := by
      apply frameConjugate_injective
      rw [← hCatalogue, h, map_one isometryMatrix, map_one toRational, map_one frameConjugate]
    rw [hOne, Matrix.trace_one] at hTrace
    norm_num at hTrace

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48pFrameLatticeAction
