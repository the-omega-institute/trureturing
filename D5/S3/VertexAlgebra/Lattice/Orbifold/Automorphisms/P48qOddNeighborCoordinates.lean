/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/Automorphisms/P48qOddNeighborCoordinates
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact signed-frame coordinates for the doubled odd neighbor of P48q. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.Automorphisms.P48qUpperFixedLattice
import Mathlib.LinearAlgebra.Matrix.ToLin
import OmegaBuild.Commands

/-!
# Ternary Construction A for the doubled odd neighbor of P48q

The checked integral frame gives both the mod-three code and the charges that
lift its coordinate multiples of three.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qOddNeighborCoordinates

open Matrix
open scoped Matrix
open LatticeGeneratingFieldLocality (bilinear)
open P48qGramCertificate (nebeGram nebeGramInverse nebeLatticeData gram_inverse_certificate)
open P48qSyndromeFrame (p48qPairingFrame)
open P48qUpperFixedLattice (doubledOddNeighbor fixedFrameVector fixed_frame_vector_pairing)

open private gram_transpose from D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate
open private p48qPairingFrame_mul_transpose p48qPairingFrame_columns_same_parity from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame
open private cancel_right pairing_det_ne_zero from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qIntegralChargeAction
open private pairings_injective pairing_dot fixedFrameVector_eq combine_pairings from
  D5.S3.VertexAlgebra.Lattice.Orbifold.Automorphisms.P48qUpperFixedLattice

local notation "Row" => (Fin 48 → ℤ)
local notation "P" => p48qPairingFrame
local notation "B" => bilinear nebeLatticeData
local notation "Q" => (nebeGramInverse * P)

/-- The signed-frame charges in the original integral lattice coordinates. -/
def beta (j : Fin 48) : Row := fun i => Q i j

private theorem beta_matrix_pairings : Qᵀ * P = (12 : ℤ) • (1 : Matrix (Fin 48) (Fin 48) ℤ) := by
  have hInv : nebeGram * nebeGramInverseᵀ = 1 := by
    simpa only [Matrix.transpose_mul, gram_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose gram_inverse_certificate
  have h : P * Qᵀ = (12 : ℤ) • (1 : Matrix (Fin 48) (Fin 48) ℤ) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, p48qPairingFrame_mul_transpose,
      Matrix.smul_mul, hInv]
  have hCancel : P * (Qᵀ * P) = P * ((12 : ℤ) • 1) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  apply Matrix.transpose_injective
  apply cancel_right (M := Pᵀ)
    (by simpa only [Matrix.det_transpose] using pairing_det_ne_zero)
  simpa only [Matrix.transpose_mul P (Qᵀ * P), Matrix.transpose_mul P ((12 : ℤ) • 1)] using
    congrArg (fun M : Matrix (Fin 48) (Fin 48) ℤ => Mᵀ) hCancel

/-- The pairing row of each signed frame charge is twelve times its coordinate vector. -/
theorem beta_pairings (j : Fin 48) : beta j ᵥ* P = Pi.single j (12 : ℤ) := by
  funext k
  change (Qᵀ * P) j k = _
  rw [beta_matrix_pairings]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Column zero recovers the distinguished fixed charge of the upper transvection. -/
theorem beta_zero : beta 0 = fixedFrameVector := by
  apply pairings_injective
  change beta 0 ᵥ* P = fixedFrameVector ᵥ* P
  rw [beta_pairings, fixedFrameVector_eq, combine_pairings]
  funext j
  by_cases hj : j = 0 <;> norm_num [hj]

private theorem distinguished_pairings : fixedFrameVector ᵥ* P = Pi.single 0 (12 : ℤ) := by
  rw [← beta_zero, beta_pairings]

/-- All signed-frame charges have the same reduction modulo two. -/
theorem beta_same_parity (j i : Fin 48) : (beta j i : ZMod 2) = (beta 0 i : ZMod 2) := by
  change (Q i j : ZMod 2) = (Q i 0 : ZMod 2)
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [p48qPairingFrame_columns_same_parity k j 0]

/-- Each concrete signed-frame charge belongs to the doubled odd neighbor. -/
theorem beta_mem_doubledOddNeighbor (j : Fin 48) : beta j ∈ doubledOddNeighbor := by
  have hEven i : (2 : ℤ) ∣ beta j i - beta 0 i := by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp (beta_same_parity j i).symm
  choose a ha using hEven
  have hSub : beta j - beta 0 = (2 : ℤ) • a := funext ha
  have h := congrFun (congrArg (fun x : Row => x ᵥ* P) hSub) 0
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul, beta_pairings, beta_pairings] at h
  refine ⟨a, ?_, 1, ?_⟩
  · rw [fixed_frame_vector_pairing, even_iff_two_dvd]
    change (Pi.single j 12 : Row) 0 - (Pi.single 0 12 : Row) 0 = 2 * (a ᵥ* P) 0 at h
    by_cases hj : j = 0
    · subst j
      rw [sub_self] at h
      exact ⟨0, by omega⟩
    · rw [Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_same] at h
      exact ⟨-3, by omega⟩
  · rw [one_smul, ← beta_zero, ← hSub, sub_add_cancel]

private def doubledNeighborGroup : AddSubgroup Row where
  carrier := doubledOddNeighbor
  zero_mem' := ⟨0, by simp [fixed_frame_vector_pairing], 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, m, rfl⟩
    refine ⟨a + b, ?_, n + m, ?_⟩
    · simp only [fixed_frame_vector_pairing, Matrix.add_vecMul, Pi.add_apply] at ha hb ⊢
      exact ha.add hb
    · simp only [smul_add, add_smul]
      abel
  neg_mem' := by
    rintro _ ⟨a, ha, n, rfl⟩
    refine ⟨-a, ?_, -n, by rw [smul_neg, neg_smul, neg_add]⟩
    simpa only [fixed_frame_vector_pairing, Matrix.neg_vecMul, Pi.neg_apply, even_neg] using ha

/-- The pairing row divided by four, in signed-frame column order. -/
def frameCoordinates (x : Row) : Row := fun j => (x ᵥ* P) j / 4

private def reduce3 (y : Row) : Fin 48 → ZMod 3 := fun j => y j

local notation "P₃" => (Matrix.map p48qPairingFrame (Int.castRingHom (ZMod 3)))

/-- The ternary code generated by the rows of the checked pairing matrix. -/
def ternaryCode : Submodule (ZMod 3) (Fin 48 → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (Matrix.row P₃))

/-- The integer rows whose ternary reductions are in the checked code. -/
def constructionA : Set Row := {y | reduce3 y ∈ ternaryCode}

private theorem reduce3_vecMul (z : Row) : reduce3 (z ᵥ* P) = reduce3 z ᵥ* P₃ :=
  funext ((Int.castRingHom (ZMod 3)).map_vecMul P z)

private theorem pairings_same_parity (a : Row) (j : Fin 48) :
    ((a ᵥ* P) j : ZMod 2) = ((a ᵥ* P) 0 : ZMod 2) := by
  simp only [Matrix.vecMul_apply_eq_sum, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [p48qPairingFrame_columns_same_parity i j 0]

/-- Division by four is exact on the doubled odd neighbor. -/
theorem frameCoordinates_spec {x : Row} (hx : x ∈ doubledOddNeighbor) :
    x ᵥ* P = (4 : ℤ) • frameCoordinates x := by
  funext j
  change (x ᵥ* P) j = 4 * ((x ᵥ* P) j / 4)
  symm
  apply Int.mul_ediv_cancel'
  obtain ⟨a, ha, n, rfl⟩ := hx
  have hEven : Even ((a ᵥ* P) j) := ZMod.intCast_eq_zero_iff_even.mp
    ((pairings_same_parity a j).trans
      (Even.intCast_zmod_two (by rwa [fixed_frame_vector_pairing] at ha)))
  obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hEven
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, distinguished_pairings]
  by_cases hj : j = 0
  · subst j
    refine ⟨b + 3 * n, ?_⟩
    simp [hb]
    ring
  · refine ⟨b, ?_⟩
    simp [hj, hb]
    ring

private theorem frameCoordinates_of_pairings {x y : Row}
    (h : x ᵥ* P = (4 : ℤ) • y) : frameCoordinates x = y := by
  funext j
  change (x ᵥ* P) j / 4 = y j
  rw [h]
  exact Int.mul_ediv_cancel_left _ (by decide)

private theorem frameCoordinates_mem {x : Row} (hx : x ∈ doubledOddNeighbor) :
    frameCoordinates x ∈ constructionA := by
  have h := frameCoordinates_spec hx
  obtain ⟨a, _, n, rfl⟩ := hx
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, distinguished_pairings] at h
  change reduce3 (frameCoordinates _) ∈ ternaryCode
  rw [ternaryCode, ← range_vecMulLinear]
  refine ⟨reduce3 ((2 : ℤ) • a), ?_⟩
  change _ ᵥ* P₃ = _
  rw [← reduce3_vecMul, Matrix.smul_vecMul]
  funext j
  have hj := congrArg (fun t : ℤ => (t : ZMod 3)) (congrFun h j)
  simp only [reduce3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at hj ⊢
  have hZero : ((Pi.single 0 12 : Row) j : ZMod 3) = 0 := by
    by_cases hj : j = 0
    · subst j
      rw [Pi.single_eq_same]
      decide
    · rw [Pi.single_eq_of_ne hj, Int.cast_zero]
  simpa only [hZero, mul_zero, add_zero, show ((4 : ℤ) : ZMod 3) = 1 by decide, one_mul] using hj

private theorem exists_neighbor_of_mem_constructionA {y : Row} (hy : y ∈ constructionA) :
    ∃ x ∈ doubledOddNeighbor, x ᵥ* P = (4 : ℤ) • y := by
  change reduce3 y ∈ ternaryCode at hy
  rw [ternaryCode, ← range_vecMulLinear] at hy
  obtain ⟨c, hc⟩ := hy
  let z : Row := fun j => (c j).val
  have hz : reduce3 z = c := funext fun j => by
    change (((c j).val : ℤ) : ZMod 3) = c j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hReduction : reduce3 (z ᵥ* P) = reduce3 y := by
    rw [reduce3_vecMul, hz]
    exact hc
  have hDiv j : (3 : ℤ) ∣ y j - (z ᵥ* P) j := by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp (congrFun hReduction j)
  choose d hd using hDiv
  refine ⟨(4 : ℤ) • z + d ᵥ* Qᵀ, ?_, ?_⟩
  · change (4 : ℤ) • z + d ᵥ* Qᵀ ∈ doubledNeighborGroup
    apply doubledNeighborGroup.add_mem
    · refine ⟨(2 : ℤ) • z, ?_, 0, by rw [zero_smul, add_zero, smul_smul]; rfl⟩
      rw [fixed_frame_vector_pairing, Matrix.smul_vecMul, even_iff_two_dvd]
      exact dvd_mul_right _ _
    · have hSum : d ᵥ* Qᵀ = ∑ j : Fin 48, d j • beta j :=
        Matrix.vecMul_eq_sum _ _
      rw [hSum]
      exact doubledNeighborGroup.sum_mem fun j _ =>
        doubledNeighborGroup.zsmul_mem (beta_mem_doubledOddNeighbor j) (d j)
  · rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, beta_matrix_pairings,
      Matrix.vecMul_smul, Matrix.vecMul_one]
    funext j
    have h := hd j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega

/-- The coordinates determine the charge uniquely on the doubled odd neighbor. -/
theorem frameCoordinates_injective : Set.InjOn frameCoordinates doubledOddNeighbor := by
  intro x hx y hy h
  apply pairings_injective
  change x ᵥ* P = y ᵥ* P
  rw [frameCoordinates_spec hx, frameCoordinates_spec hy, h]

/-- The image is exactly the integer preimage of the ternary row span. -/
theorem frameCoordinates_image : frameCoordinates '' doubledOddNeighbor = constructionA := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact frameCoordinates_mem hx
  · intro hy
    obtain ⟨x, hx, h⟩ := exists_neighbor_of_mem_constructionA hy
    exact ⟨x, hx, frameCoordinates_of_pairings h⟩

/-- An integral charge belongs to the doubled odd neighbor exactly when its
pairing row is four times a row in the ternary Construction A preimage. -/
theorem mem_doubledOddNeighbor_iff (x : Row) :
    x ∈ doubledOddNeighbor ↔ ∃ y ∈ constructionA, x ᵥ* P = (4 : ℤ) • y := by
  constructor
  · intro hx
    exact ⟨frameCoordinates x, frameCoordinates_mem hx, frameCoordinates_spec hx⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, hz, he⟩ := exists_neighbor_of_mem_constructionA hy
    rwa [pairings_injective (h.trans he.symm)]

/-- The squared norm of the doubled charge is four thirds times the sum of
the squares of its integral signed-frame coordinates. -/
theorem frameCoordinates_norm {x : Row} (hx : x ∈ doubledOddNeighbor) :
    (B x x : ℚ) = (4 / 3 : ℚ) * ∑ j : Fin 48, (frameCoordinates x j : ℚ) ^ 2 := by
  have h := pairing_dot x x
  rw [frameCoordinates_spec hx, smul_dotProduct, dotProduct_smul] at h
  have hInt : 3 * B x x = 4 * ∑ j : Fin 48, frameCoordinates x j ^ 2 := by
    simp only [dotProduct, smul_eq_mul, pow_two] at h ⊢
    linarith only [h]
  have hRat : (3 : ℚ) * (B x x : ℚ) =
      4 * ∑ j : Fin 48, (frameCoordinates x j : ℚ) ^ 2 := by exact_mod_cast hInt
  linarith only [hRat]

#print axioms beta_zero
#print axioms beta_same_parity
#print axioms beta_pairings
#print axioms beta_mem_doubledOddNeighbor
#print axioms frameCoordinates_spec
#print axioms frameCoordinates_injective
#print axioms frameCoordinates_image
#print axioms mem_doubledOddNeighbor_iff
#print axioms frameCoordinates_norm

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qOddNeighborCoordinates
