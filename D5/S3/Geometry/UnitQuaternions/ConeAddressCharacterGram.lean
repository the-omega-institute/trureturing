/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational character coordinates of an antipodally matched tetrahedral Gram and its adjoints. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.Data.Matrix.Block
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
  (Address Corner Operator fixedAlgebra normalMove transport)
open Matrix
open scoped BigOperators

abbrev Side := Fin 2

/-- The rational Gram in antipodally matched tetrahedral coordinates. The
parameters give the same-side diagonal and off-diagonal coefficients and their cross-side counterparts. -/
def addressKernel (a b c d : ℚ) : Operator :=
  fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then a else b)
    else (if x.2 = y.2 then c else d)

def character (t x : Corner) : ℚ := if t.1 * x.1 + t.2 * x.2 = 0 then 1 else -1

private theorem character_sum (t : Corner) :
    (∑ x, character t x) = if t = 0 then 4 else 0 := by
  rcases t with ⟨t₁,t₂⟩
  fin_cases t₁ <;> fin_cases t₂ <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, character]

private theorem character_orthogonal (s t : Corner) :
    (∑ x, character s x * character t x) = if s = t then 4 else 0 := by
  rcases s with ⟨s₁,s₂⟩
  rcases t with ⟨t₁,t₂⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases t₁ <;> fin_cases t₂ <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, character]

/-- Columns of the rational Walsh character basis in the original addresses. -/
def characterBasis : Operator :=
  fun x y => if x.1 = y.1 then character y.2 x.2 / 2 else 0

theorem character_basis_orthogonal : characterBasis.transpose * characterBasis = 1 := by
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ k : Side, ∑ x : Corner, characterBasis (k,x) (i,s) *
    characterBasis (k,x) (j,t)) = (1 : Operator) (i,s) (j,t)
  have collapsed (k : Side) :
      (∑ x : Corner, characterBasis (k,x) (i,s) * characterBasis (k,x) (j,t)) =
        if k = i then (if i = j then (∑ x, character s x * character t x) / 4 else 0)
        else 0 := by
    by_cases hi : k = i
    · subst k
      by_cases hj : i = j
      · simp only [characterBasis,hj,ite_true]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        ring
      · simp [characterBasis,hj]
    · simp [characterBasis,hi]
  simp_rw [collapsed]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), character_orthogonal]
  by_cases side : i = j
  · subst j
    by_cases corner : s = t <;> simp [Matrix.one_apply, corner]
  · simp [side]

private theorem pure_corner_pairing (a b : ℚ) (s t : Corner) :
    (∑ x, ∑ y, character s x * (if x = y then a else b) * character t y) =
      ((a-b) * (if s=t then 4 else 0) + b * (if s=0 then 4 else 0) * (if t=0 then 4 else 0)) := by
  have row (x : Corner) :
      (∑ y, character s x * (if x=y then a else b) * character t y) =
      (a-b) * (character s x * character t x) + b * character s x * (∑ y, character t y) := by
    have term (y : Corner) : character s x * (if x=y then a else b) * character t y =
      (if y=x then (a-b) * (character s x * character t x) else 0) +
        b * character s x * character t y := by
      by_cases equal : x=y
      · subst y
        simp only [ite_true]
        ring
      · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal),zero_add]
        ring
    simp_rw [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  simp_rw [row,Finset.sum_add_distrib,← Finset.mul_sum, ← Finset.sum_mul, character_orthogonal,
    character_sum]
  rw [← Finset.mul_sum, character_sum]

/-- The two-side block after the rational character transform. -/
def characterBlock (a b c d : ℚ) (t : Corner) : Matrix Side Side ℚ :=
  fun i j =>
    if i=j then (a-b) + (if t=0 then 4*b else 0)
    else (c-d) + (if t=0 then 4*d else 0)

/-- The rational Walsh change of basis separates the four corner characters.
Its Gram matrix is block diagonal with the stated opposite-side couplings. -/
theorem character_pairing (a b c d : ℚ) (i j : Side) (s t : Corner) :
    (∑ x, ∑ y, character s x * addressKernel a b c d (i,x) (j,y) * character t y) / 4 =
      if s=t then characterBlock a b c d t i j else 0 := by
  by_cases side : i=j
  · simp only [addressKernel,characterBlock,side,ite_true,pure_corner_pairing]
    by_cases st : s=t
    · subst s
      by_cases zero : t=0 <;> (simp [zero]; try ring)
    · by_cases s0 : s=0 <;> by_cases t0 : t=0
      · exact False.elim (st (s0.trans t0.symm))
      all_goals (simp [st,s0,t0]; try simp [Ne.symm t0])
  · simp only [addressKernel,characterBlock,side,ite_false,pure_corner_pairing]
    by_cases st : s=t
    · subst s
      by_cases zero : t=0 <;> (simp [zero]; try ring)
    · by_cases s0 : s=0 <;> by_cases t0 : t=0
      · exact False.elim (st (s0.trans t0.symm))
      all_goals (simp [st,s0,t0]; try simp [Ne.symm t0])

def twelveCopyBlock (t : Corner) : Matrix Side Side ℚ := characterBlock 729 1 0 64 t

theorem twelve_copy_blocks (t : Corner) :
    twelveCopyBlock t = if t=0 then !![732,192;192,732] else !![728,-64;-64,728] := by
  by_cases zero : t=0 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [twelveCopyBlock,characterBlock,zero]

private theorem twelve_block_invertible (t : Corner) : IsUnit (twelveCopyBlock t).det := by
  rw [isUnit_iff_ne_zero, twelve_copy_blocks]
  by_cases zero : t=0 <;> norm_num [zero,Matrix.det_fin_two]

/-- Each rational block has the unique adjoint H⁻¹ Aᵀ H with respect to H. -/
theorem twelve_copy_adjoint (t : Corner) (A B : Matrix Side Side ℚ) :
    twelveCopyBlock t * B = A.transpose * twelveCopyBlock t ↔
      B = (twelveCopyBlock t)⁻¹ * A.transpose * twelveCopyBlock t := by
  let H := twelveCopyBlock t
  have invertible : IsUnit H.det := twelve_block_invertible t
  constructor
  · intro pairing
    have equation := congrArg (fun M : Matrix Side Side ℚ => H⁻¹ * M) pairing
    change H⁻¹ * (H * B) = H⁻¹ * (A.transpose * H) at equation
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ invertible, Matrix.mul_assoc] using equation
  · rintro rfl
    change H * (H⁻¹ * A.transpose * H) = A.transpose * H
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ invertible]

/-- The even-sign tetrahedron is labelled by two signs and their parity; the
other tetrahedron is reached by applying the antipodal sign to all three. -/
def cubeVertex (x : Address) : Fin 3 → Fin 2 :=
  ![x.2.1 + x.1, x.2.2 + x.1, x.2.1 + x.2.2 + x.1]

/-- The stated twelve-copy Gram, given by Hamming distance in the physical cube. -/
def phaseFixedGram : Operator :=
  fun x y => ![(1 : ℚ),64/729,1/729,0,0]
    ⟨hammingDist (cubeVertex x) (cubeVertex y), by
      have bound := hammingDist_le_card_fintype (x := cubeVertex x) (y := cubeVertex y)
      simpa using Nat.lt_of_le_of_lt bound (by decide : Fintype.card (Fin 3) < 5)⟩

private theorem phase_fixed_entries (x y : Address) :
    729 * phaseFixedGram x y = addressKernel 729 1 0 64 x y := by
  fin_cases x <;> fin_cases y <;> decide +kernel

/-- The physical bilinear pairing of two rational character columns. -/
def phaseFixedPairing (s t : Corner) (i j : Side) : ℚ :=
  (∑ x, ∑ y, character s x * phaseFixedGram (i,x) (j,y) * character t y) / 4

/-- The physical Gram pairs distinct corner characters orthogonally.
Each matching character gives its two-side block divided by 729. -/
theorem phase_fixed_character_pairing (s t : Corner) (i j : Side) :
    phaseFixedPairing s t i j = (if s=t then twelveCopyBlock t i j else 0)/729 := by
  unfold phaseFixedPairing
  have compare (x y : Corner) :
      phaseFixedGram (i,x) (j,y) =
        addressKernel 729 1 0 64 (i,x) (j,y) / 729 := by
    apply (eq_div_iff (by norm_num : (729 : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact phase_fixed_entries (i,x) (j,y)
  have term (x y : Corner) :
      character s x * phaseFixedGram (i,x) (j,y) * character t y =
        (character s x * addressKernel 729 1 0 64 (i,x) (j,y) * character t y) / 729 := by
    rw [compare]
    ring
  simp_rw [term, ← Finset.sum_div]
  rw [div_div, mul_comm (729 : ℚ), ← div_div]
  exact congrArg (· / 729) (character_pairing 729 1 0 64 i j s t)

/-- Scaling both Gram matrices by the physical denominator leaves the adjoint unchanged. -/
theorem phase_fixed_adjoint (t : Corner) (A B : Matrix Side Side ℚ) :
    ((1/729 : ℚ) • twelveCopyBlock t) * B =
        A.transpose * ((1/729 : ℚ) • twelveCopyBlock t) ↔
      B = (twelveCopyBlock t)⁻¹ * A.transpose * twelveCopyBlock t := by
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact (smul_right_injective _ (by norm_num : (1/729 : ℚ) ≠ 0)).eq_iff.trans
    (twelve_copy_adjoint t A B)

private def permMatrix (d : Corner) : Operator := (transport (normalMove d)).permMatrix ℚ
private def eigenDiagonal (d : Corner) : Operator := Matrix.diagonal fun x => character x.2 d

private theorem left_inverse : characterBasis * characterBasis.transpose = 1 :=
  mul_eq_one_comm.mp character_basis_orthogonal

private theorem character_translation :
    ∀ (d s t : Corner), character t (d + s) = character t s * character t d := by
  decide +kernel

private theorem intertwines (d : Corner) :
    permMatrix d * characterBasis = characterBasis * eigenDiagonal d := by
  change (transport (normalMove d)).toPEquiv.toMatrix * characterBasis =
    characterBasis * eigenDiagonal d
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [eigenDiagonal, Matrix.mul_diagonal]
  change (if i=j then character y (d+x)/2 else 0) =
    (if i=j then character y x/2 else 0) * character y d
  rw [character_translation]
  split
  · ring
  · simp

private theorem permutation_conjugate (d : Corner) :
    permMatrix d = characterBasis * eigenDiagonal d * characterBasis.transpose := by
  have h := congrArg (fun z : Operator => z * characterBasis.transpose) (intertwines d)
  simpa only [mul_assoc (permMatrix d), left_inverse, mul_one] using h

/-- Put an address operator in its two-side, four-character coordinates. -/
def fourier (A : Operator) : Operator := characterBasis.transpose * A * characterBasis

private def inverseFourier (A : Operator) : Operator := characterBasis * A * characterBasis.transpose

private theorem basis_cancel (A : Operator) : fourier (inverseFourier A) = A := by
  unfold fourier inverseFourier
  simp only [← mul_assoc, character_basis_orthogonal, one_mul, mul_assoc A,
    character_basis_orthogonal, mul_one]

private theorem source_cancel (A : Operator) : inverseFourier (fourier A) = A := by
  unfold fourier inverseFourier
  simp only [← mul_assoc, left_inverse, one_mul, mul_assoc A, left_inverse, mul_one]

private theorem fourier_mul (A B : Operator) : fourier (A * B) = fourier A * fourier B := by
  unfold fourier
  calc
    _ = characterBasis.transpose * A * 1 * B * characterBasis := by simp [mul_assoc]
    _ = _ := by rw [← left_inverse]; simp [mul_assoc]

private theorem separation : ∀ s t : Corner, s ≠ t → ∃ d : Corner, character s d ≠ character t d := by
  decide +kernel

private theorem translated_comm_iff (A : Operator) (d : Corner) :
    permMatrix d * A = A * permMatrix d ↔ eigenDiagonal d * fourier A = fourier A * eigenDiagonal d := by
  have eigen : fourier (permMatrix d) = eigenDiagonal d := by
    rw [permutation_conjugate]
    exact basis_cancel _
  constructor
  · intro hc
    have h := congrArg fourier hc
    simpa only [fourier_mul, eigen] using h
  · intro comm
    apply_fun fourier
    · simpa only [fourier_mul, eigen] using comm
    · intro x y eq
      exact (source_cancel x).symm.trans ((congrArg inverseFourier eq).trans (source_cancel y))

private theorem fixed_iff_diag (A : Operator) :
    A ∈ fixedAlgebra normalMove ↔ ∀ d, eigenDiagonal d * fourier A = fourier A * eigenDiagonal d := by
  simp only [fixedAlgebra, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun d => translated_comm_iff A d

/-- The operators commuting with all cone translations are exactly the
operators with no coupling between distinct characters. -/
theorem commutant_fourier_blocks_iff (A : Operator) :
    A ∈ fixedAlgebra normalMove ↔
      ∀ x y : Address, x.2 ≠ y.2 → (fourier A) x y = 0 := by
  rw [fixed_iff_diag]
  constructor
  · intro comm x y different
    obtain ⟨d, sep⟩ := separation x.2 y.2 different
    have h := congrFun (congrFun (comm d) x) y
    rw [eigenDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (fourier A x y)] at h
    have nonzero : character x.2 d - character y.2 d ≠ 0 := sub_ne_zero.mpr sep
    have zero : (character x.2 d - character y.2 d) * fourier A x y = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp zero).resolve_left nonzero
  · intro blocks d
    ext x y
    rw [eigenDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases same : x.2 = y.2
    · rw [same, mul_comm]
    · rw [blocks x y same, mul_zero, zero_mul]


private theorem fourier_transpose (A : Operator) : fourier A.transpose = (fourier A).transpose := by
  simp only [fourier, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]

private theorem physical_fourier_entry (i j : Side) (s t : Corner) :
    (fourier phaseFixedGram) (i,s) (j,t) = phaseFixedPairing s t i j := by
  have row (k : Side) (y : Corner) :
      (characterBasis.transpose * phaseFixedGram) (i,s) (k,y) =
        ∑ x, (character s x / 2) * phaseFixedGram (i,x) (k,y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have collapse (l : Side) (x : Corner) :
        characterBasis.transpose (i,s) (l,x) * phaseFixedGram (l,x) (k,y) =
          if l=i then (character s x / 2) * phaseFixedGram (i,x) (k,y) else 0 := by
      by_cases h : l=i
      · subst l
        simp [characterBasis]
      · simp [characterBasis,h]
    simp_rw [collapse, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [fourier, Matrix.mul_apply, Fintype.sum_prod_type]
  have collapse (k : Side) (y : Corner) :
      (characterBasis.transpose * phaseFixedGram) (i,s) (k,y) * characterBasis (k,y) (j,t) =
        if k=j then ((∑ x, (character s x / 2) * phaseFixedGram (i,x) (j,y)) *
          (character t y / 2)) else 0 := by
    by_cases h : k=j
    · subst k
      simp [row, characterBasis]
    · simp [characterBasis,h]
  simp_rw [collapse, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold phaseFixedPairing
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem fourier_physical_gram :
    fourier phaseFixedGram = Matrix.blockDiagonal (fun t => (1/729 : ℚ) • twelveCopyBlock t) := by
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [physical_fourier_entry, phase_fixed_character_pairing, Matrix.blockDiagonal_apply]
  by_cases h : s=t
  · subst s
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [h]

private theorem reconstruct_commutant (A : Operator) (h : A ∈ fixedAlgebra normalMove) :
    Matrix.blockDiagonal (Matrix.blockDiag (fourier A)) = fourier A := by
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases eq : s=t
  · subst s
    exact Matrix.blockDiagonal_apply_eq _ _ _ _
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ eq,
      (commutant_fourier_blocks_iff A).mp h _ _ eq]

/-- On the actual cone-address commutant the physical pairing determines
the adjoint on each of its four character blocks. -/
theorem commutant_adjoint_iff (A B : fixedAlgebra normalMove) :
    phaseFixedGram * B.val = A.val.transpose * phaseFixedGram ↔
      ∀ t, Matrix.blockDiag (fourier B.val) t =
        (twelveCopyBlock t)⁻¹ * (Matrix.blockDiag (fourier A.val) t).transpose * twelveCopyBlock t := by
  have injective : Function.Injective fourier := by
    intro x y same
    exact (source_cancel x).symm.trans ((congrArg inverseFourier same).trans (source_cancel y))
  rw [← injective.eq_iff, fourier_mul, fourier_mul, fourier_transpose, fourier_physical_gram]
  rw [← reconstruct_commutant A.val A.property, ← reconstruct_commutant B.val B.property]
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul,
    Matrix.blockDiagonal_injective.eq_iff, funext_iff]
  simpa only [Matrix.blockDiag_blockDiagonal] using
    (forall_congr' fun t => phase_fixed_adjoint t (Matrix.blockDiag (fourier A.val) t)
      (Matrix.blockDiag (fourier B.val) t))

/-- The extending algebra is the product of the two-dimensional character blocks. -/
theorem normal_commutant_alg_equiv :
    Nonempty (fixedAlgebra normalMove ≃ₐ[ℚ] (Corner → Matrix Side Side ℚ)) :=
  ⟨{
  toFun A := Matrix.blockDiag (fourier A.val)
  invFun B := ⟨inverseFourier (Matrix.blockDiagonal B), (commutant_fourier_blocks_iff _).2 (by
    rw [basis_cancel]
    intro i j different
    simp [Matrix.blockDiagonal_apply,different])⟩
  left_inv A := by
    apply Subtype.ext
    exact congrArg inverseFourier (reconstruct_commutant A.val A.property) |>.trans (source_cancel _)
  right_inv B := by simp [basis_cancel]
  map_add' A B := by
    change Matrix.blockDiag (fourier (A.val + B.val)) = _
    simp only [fourier,Matrix.mul_add,Matrix.add_mul]
    rfl
  map_mul' A B := by
    change Matrix.blockDiag (fourier (A.val * B.val)) =
      Matrix.blockDiag (fourier A.val) * Matrix.blockDiag (fourier B.val)
    rw [fourier_mul A.val B.val, ← reconstruct_commutant A.val A.property,
      ← reconstruct_commutant B.val B.property, ← Matrix.blockDiagonal_mul,
      Matrix.blockDiag_blockDiagonal,
      Matrix.blockDiag_blockDiagonal, Matrix.blockDiag_blockDiagonal]
    rfl
  commutes' q := by
    change Matrix.blockDiag (fourier (algebraMap ℚ Operator q)) = algebraMap ℚ _ q
    have eq : fourier (algebraMap ℚ Operator q) = algebraMap ℚ Operator q := by
      unfold fourier
      rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,
        character_basis_orthogonal]
    rw [eq]
    funext t
    ext i j
    by_cases h : i = j <;>
      simp [Matrix.blockDiag,Algebra.algebraMap_eq_smul_one,Matrix.one_apply,h]
 }⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram
