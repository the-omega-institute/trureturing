/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Rational character coordinates of an antipodally matched tetrahedral Gram and its adjoints. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner Operator)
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
  · simp [Matrix.one_apply, side]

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
      by_cases zero : t=0 <;> simp [zero] <;> ring
    · by_cases s0 : s=0 <;> by_cases t0 : t=0
      · exact False.elim (st (s0.trans t0.symm))
      all_goals (simp [st,s0,t0] <;> try simp [Ne.symm t0])
  · simp only [addressKernel,characterBlock,side,ite_false,pure_corner_pairing]
    by_cases st : s=t
    · subst s
      by_cases zero : t=0 <;> simp [zero] <;> ring
    · by_cases s0 : s=0 <;> by_cases t0 : t=0
      · exact False.elim (st (s0.trans t0.symm))
      all_goals (simp [st,s0,t0] <;> try simp [Ne.symm t0])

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

private theorem cube_address_bijective : Function.Bijective cubeVertex := by decide +kernel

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

end D5.S3.Geometry.UnitQuaternions.ConeAddressCharacterGram
