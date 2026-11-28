/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/Automorphisms/P48qUpperFixedLattice
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/Automorphisms/P48qUpperFixedLattice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The saturated upper-transvection fixed lattice and its norm-twelve shell. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qIntegralChargeAction
import Mathlib.GroupTheory.OrderOfElement
import OmegaBuild.Commands

/-!
# The upper-transvection fixed lattice of P48q

A fixed charge has one free pairing on the distinguished frame column and
constant pairings on the other forty-seven. Two integral charge coordinates
recover the coefficients in the fixed basis.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxRecDepth 4096

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qUpperFixedLattice

open Matrix
open scoped Matrix
open P48qFrameAction (frameAction upper frameAction_inv_transpose)
open P48qIntegralChargeAction (chargeMatrices chargeMatrices_intertwine realization)
open P48qGramCertificate (nebeLatticeData nebeGram nebeGramInverse gram_inverse_certificate)
open P48qSyndromeFrame (p48qPairingFrame)
open LatticeGeneratingFieldLocality (bilinear)

open private frameAction_apply upper_columns upperColumns columnSource columnSign from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFrameAction
open private p48qPairingFrame_mul_transpose from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame
open private dotOfFn_eq from D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate

local notation "Row" => (Fin 48 → ℤ)
local notation "P" => p48qPairingFrame
local notation "B" => bilinear nebeLatticeData

/-- The norm-six basis charge in the original integral coordinates. -/
def fixedBasisSix : Row :=
  ![6, 1, -1, -4, -2, -2, 2, 1, 1, 2, -1, -1, -2, 1, 2, 2, 1, 2, -1, 1, 0, -2, 1, 0,
    -1, 0, 0, 1, 0, -2, -1, 0, 1, -1, 0, 0, 1, 2, -1, 0, 0, 0, 1, -1, 1, -1, 1, -1]

/-- The norm-eight basis charge in the original integral coordinates. -/
def fixedBasisEight : Row :=
  ![-8, -3, 0, 8, 0, 6, -10, -7, -5, 0, -7, -1, -7, -3, 2, -2, -4, -2, 2, 0, -4, -3,
    -2, 0, 3, -4, 1, -3, 2, 0, 2, 3, 1, -2, 1, 0, 2, 2, -2, 0, 0, 1, 1, -1, 2, -1, -1, 1]

/-- The charge with the pairings of column zero of the checked norm-twelve frame. -/
def fixedFrameVector : Row := fixedBasisSix - fixedBasisEight

private def combine (a b : ℤ) : Row :=
  a • fixedBasisSix + b • fixedBasisEight

private def upperSource : Fin 48 → Fin 48 := columnSource upperColumns

private theorem upperSource_zero : upperSource 0 = 0 := by decide +kernel

set_option maxHeartbeats 2500000 in
-- Check the finite orbit by iterating the certified inverse column permutation.
private theorem upperSource_orbit (j : Fin 48) (hj : j ≠ 0) :
    ∃ n : Fin 47, upperSource^[n.val] 1 = j := by
  have h : j = 0 ∨ ∃ n : Fin 47, upperSource^[n.val] 1 = j := by
    fin_cases j <;> decide +kernel
  exact h.resolve_left hj

private theorem frameAction_upper_vecMul (y : Fin 48 → ℤ) (j : Fin 48) :
    (y ᵥ* frameAction upper) j = y (upperSource j) := by
  have ht : frameAction upper = (frameAction upper⁻¹)ᵀ := by
    simpa only [inv_inv] using frameAction_inv_transpose upper⁻¹
  have hs : columnSign upperColumns j = 1 := by fin_cases j <;> decide +kernel
  rw [ht, Matrix.vecMul_apply_eq_sum]
  simp only [Matrix.transpose_apply, frameAction_apply, (upper_columns j).1,
    (upper_columns j).2, hs]
  rw [Finset.sum_eq_single (upperSource j)]
  · simp [upperSource]
  · intro i _ hi
    have hne : columnSource upperColumns j ≠ i := Ne.symm hi
    simp [hne]
  · simp

private theorem pairings_injective : Function.Injective (fun x : Fin 48 → ℤ => x ᵥ* P) := by
  have hr : P * (Pᵀ * nebeGramInverse) = (12 : ℤ) • (1 : P48qFrameAction.ChargeMatrix) := by
    rw [← Matrix.mul_assoc, p48qPairingFrame_mul_transpose, Matrix.smul_mul,
      mul_eq_one_comm.mp gram_inverse_certificate]
  intro x y h
  have he := congrArg (fun z => z ᵥ* (Pᵀ * nebeGramInverse)) h
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hr, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_one, Matrix.vecMul_one] at he
  funext j
  exact mul_left_cancel₀ (by decide : (12 : ℤ) ≠ 0) (congrFun he j)

private theorem upper_fixed_iff (x : Row) :
    x ᵥ* chargeMatrices upper = x ↔ ∀ j : Fin 48, j ≠ 0 → (x ᵥ* P) j = (x ᵥ* P) 1 := by
  have hIntertwine : (x ᵥ* chargeMatrices upper) ᵥ* P = (x ᵥ* P) ᵥ* frameAction upper := by
    rw [Matrix.vecMul_vecMul, chargeMatrices_intertwine, ← Matrix.vecMul_vecMul]
  constructor
  · intro hx j hj
    rw [hx] at hIntertwine
    have hs (i : Fin 48) : (x ᵥ* P) (upperSource i) = (x ᵥ* P) i := by
      rw [← frameAction_upper_vecMul (x ᵥ* P) i, ← hIntertwine]
    obtain ⟨n, hn⟩ := upperSource_orbit j hj
    have hIter (k : ℕ) : (x ᵥ* P) (upperSource^[k] 1) = (x ᵥ* P) 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hs, ih]
    rw [← hn, hIter]
  · intro hx
    apply pairings_injective
    change (x ᵥ* chargeMatrices upper) ᵥ* P = x ᵥ* P
    rw [hIntertwine]
    have hs (i : Fin 48) (hi : i ≠ 0) : upperSource i ≠ 0 := by
      fin_cases i <;> first | contradiction | decide +kernel
    funext j
    rw [frameAction_upper_vecMul]
    by_cases hj : j = 0
    · rw [hj, upperSource_zero]
    · exact (hx _ (hs j hj)).trans (hx _ hj).symm

private def pairingRow (x : Row) : List ℤ :=
  List.ofFn fun j : Fin 48 =>
    (List.zipWith (· * ·) (List.ofFn x) (List.ofFn fun i : Fin 48 => P i j)).sum

private theorem pairingRow_eq (x : Row) :
    pairingRow x = List.ofFn (x ᵥ* P) := by
  simp only [pairingRow, dotOfFn_eq]
  rfl

private theorem six_pairings :
    fixedBasisSix ᵥ* P = fun j => if j = 0 then 5 else 1 := by
  apply List.ofFn_injective
  rw [← pairingRow_eq]
  decide +kernel

private theorem eight_pairings :
    fixedBasisEight ᵥ* P = fun j => if j = 0 then -7 else 1 := by
  apply List.ofFn_injective
  rw [← pairingRow_eq]
  decide +kernel

private theorem combine_pairings (a b : ℤ) :
    combine a b ᵥ* P = fun j => if j = 0 then 5 * a - 7 * b else a + b := by
  rw [combine, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
    six_pairings, eight_pairings]
  funext j
  by_cases hj : j = 0
  · simp [hj]
    ring
  · simp [hj]

private theorem combine_coordinates (a b : ℤ) :
    combine a b 2 = -a ∧ combine a b 26 = b := by
  have hu : fixedBasisSix 2 = -1 ∧ fixedBasisSix 26 = 0 := by decide +kernel
  have hv : fixedBasisEight 2 = 0 ∧ fixedBasisEight 26 = 1 := by decide +kernel
  simp [combine, hu.1, hu.2, hv.1, hv.2]

private theorem eq_combine_of_upper_fixed (x : Row)
    (hx : x ᵥ* chargeMatrices upper = x) : x = combine (-x 2) (x 26) := by
  let c := (x ᵥ* P) 0
  let d := (x ᵥ* P) 1
  have hScaled : (12 : ℤ) • x = combine (c + 7 * d) (5 * d - c) := by
    apply pairings_injective
    change ((12 : ℤ) • x) ᵥ* P = combine (c + 7 * d) (5 * d - c) ᵥ* P
    rw [Matrix.smul_vecMul, combine_pairings]
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [ite_true, Pi.smul_apply, smul_eq_mul]
      change 12 * c = _
      ring
    · simp only [ite_eq_right hj, Pi.smul_apply, smul_eq_mul, (upper_fixed_iff x).mp hx j hj]
      change 12 * d = _
      ring
  have ha : c + 7 * d = 12 * (-x 2) := by
    have h := congrFun hScaled 2
    rw [(combine_coordinates _ _).1] at h
    change 12 * x 2 = -(c + 7 * d) at h
    omega
  have hb : 5 * d - c = 12 * x 26 := by
    have h := congrFun hScaled 26
    rw [(combine_coordinates _ _).2] at h
    exact h.symm
  rw [ha, hb] at hScaled
  funext i
  apply mul_left_cancel₀ (by decide : (12 : ℤ) ≠ 0)
  have h := congrFun hScaled i
  simp only [combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith only [h, show (12 * (-x 2)) * fixedBasisSix i + (12 * x 26) * fixedBasisEight i =
    12 * (-x 2 * fixedBasisSix i + x 26 * fixedBasisEight i) by ring]

/-- Every integer charge fixed by the concrete upper transvection is a unique
integer combination of the displayed basis. The coefficients are recovered at
coordinates two and twenty-six of the original integral charge. -/
theorem upper_fixed_iff_existsUnique (x : Row) :
    x ᵥ* chargeMatrices upper = x ↔
      ∃! coeff : ℤ × ℤ, x = coeff.1 • fixedBasisSix + coeff.2 • fixedBasisEight := by
  constructor
  · intro hx
    refine ⟨(-x 2, x 26), eq_combine_of_upper_fixed x hx, ?_⟩
    rintro ⟨a, b⟩ (he : x = combine a b)
    apply Prod.ext
    · have h := (congrFun he 2).trans (combine_coordinates a b).1
      change a = -x 2
      omega
    · exact ((congrFun he 26).trans (combine_coordinates a b).2).symm
  · rintro ⟨⟨a, b⟩, (he : x = combine a b), _⟩
    rw [he, upper_fixed_iff, combine_pairings]
    intro j hj
    simp [hj]

/-- The fixed lattice is saturated in the native integral charge lattice. -/
theorem upper_fixed_saturated (x : Row) (m : ℤ) (hm : m ≠ 0)
    (hx : (m • x) ᵥ* chargeMatrices upper = m • x) :
    x ᵥ* chargeMatrices upper = x := by
  rw [Matrix.smul_vecMul] at hx
  funext j
  exact mul_left_cancel₀ hm (congrFun hx j)

private theorem bilinear_eq_dot (x y : Row) :
    B x y = x ⬝ᵥ (nebeGram *ᵥ y) := by
  change (∑ i : Fin 48, ∑ j : Fin 48, x i * nebeGram i j * y j) = _
  rw [Matrix.dot_mulVec_eq_sum_sum]
  exact Finset.sum_comm

private theorem pairing_dot (x y : Row) :
    (x ᵥ* P) ⬝ᵥ (y ᵥ* P) = 12 * B x y := by
  have hy : y ᵥ* P = Pᵀ *ᵥ y := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [hy, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    p48qPairingFrame_mul_transpose, Matrix.vecMul_smul, smul_dotProduct,
    ← Matrix.dotProduct_mulVec, bilinear_eq_dot]
  rfl

private theorem combine_bilinear (a b c d : ℤ) :
    B (combine a b) (combine c d) = 6 * a * c + a * d + b * c + 8 * b * d := by
  have h := pairing_dot (combine a b) (combine c d)
  rw [combine_pairings, combine_pairings, dotProduct, Fin.sum_univ_succ] at h
  have hTail (j : Fin 47) : j.succ ≠ (0 : Fin 48) := j.succ_ne_zero
  simp only [ite_true, ite_eq_right (hTail _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  apply mul_left_cancel₀ (by decide : (12 : ℤ) ≠ 0)
  linear_combination -h

/-- The Gram matrix in the order (norm six, norm eight). -/
theorem fixed_basis_gram :
    B fixedBasisSix fixedBasisSix = 6 ∧ B fixedBasisSix fixedBasisEight = 1 ∧
      B fixedBasisEight fixedBasisSix = 1 ∧ B fixedBasisEight fixedBasisEight = 8 := by
  have hSix : combine 1 0 = fixedBasisSix := by simp [combine]
  have hEight : combine 0 1 = fixedBasisEight := by simp [combine]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hSix] using combine_bilinear 1 0 1 0
  · simpa [hSix, hEight] using combine_bilinear 1 0 0 1
  · simpa [hSix, hEight] using combine_bilinear 0 1 1 0
  · simpa [hEight] using combine_bilinear 0 1 0 1

private theorem fixedFrameVector_eq : fixedFrameVector = combine 1 (-1) := by
  simp [fixedFrameVector, combine, sub_eq_add_neg]

private theorem neg_fixedFrameVector_eq : -fixedFrameVector = combine (-1) 1 := by
  simp [fixedFrameVector, combine, sub_eq_neg_add]

/-- The lattice pairing with the distinguished fixed vector is exactly column
zero of the checked pairing frame. -/
theorem fixed_frame_vector_pairing (x : Row) :
    B x fixedFrameVector = (x ᵥ* P) 0 := by
  have h := pairing_dot x fixedFrameVector
  have hFrame : fixedFrameVector ᵥ* P = Pi.single (0 : Fin 48) (12 : ℤ) := by
    rw [fixedFrameVector_eq, combine_pairings]
    funext j
    by_cases hj : j = 0
    · subst j
      decide
    · simp [hj]
  rw [hFrame, dotProduct_single] at h
  omega

private theorem norm_twelve_coefficients (a b : ℤ)
    (h : B (combine a b) (combine a b) = 12) :
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  rw [combine_bilinear] at h
  have ha : a ^ 2 < (2 : ℤ) ^ 2 := by nlinarith only [h, sq_nonneg (a + 8 * b)]
  have hb : b ^ 2 < (2 : ℤ) ^ 2 := by nlinarith only [h, sq_nonneg (6 * a + b)]
  obtain ⟨ha₁, ha₂⟩ := abs_lt_of_sq_lt_sq' ha (by decide)
  obtain ⟨hb₁, hb₂⟩ := abs_lt_of_sq_lt_sq' hb (by decide)
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

/-- The complete norm-twelve shell of the upper-transvection fixed lattice,
identified with the two signs of the checked frame vector in column zero. -/
theorem upper_fixed_norm_twelve_iff (x : Row) :
    (x ᵥ* chargeMatrices upper = x ∧ B x x = 12) ↔
      x = fixedFrameVector ∨ x = -fixedFrameVector := by
  constructor
  · rintro ⟨hx, hNorm⟩
    obtain ⟨⟨a, b⟩, (he : x = combine a b), _⟩ := (upper_fixed_iff_existsUnique x).mp hx
    rw [he] at hNorm ⊢
    rcases norm_twelve_coefficients a b hNorm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl fixedFrameVector_eq.symm
    · exact Or.inr neg_fixedFrameVector_eq.symm
  · intro h
    rcases h with h | h
    · rw [h, fixedFrameVector_eq]
      constructor
      · rw [upper_fixed_iff, combine_pairings]
        intro j hj
        simp [hj]
      · norm_num [combine_bilinear]
    · rw [h, neg_fixedFrameVector_eq]
      constructor
      · rw [upper_fixed_iff, combine_pairings]
        intro j hj
        simp [hj]
      · norm_num [combine_bilinear]

/-- The concrete upper charge action in the left-action convention. -/
def upperChargePerm : Equiv.Perm Row :=
  (realization (Additive.ofMul upper)).toEquiv

private theorem upperChargePerm_fixed_iff (x : Row) :
    upperChargePerm x = x ↔ x ᵥ* chargeMatrices upper = x := by
  change x ᵥ* chargeMatrices upper⁻¹ = x ↔ x ᵥ* chargeMatrices upper = x
  constructor
  · intro hx
    calc
      x ᵥ* chargeMatrices upper = (x ᵥ* chargeMatrices upper⁻¹) ᵥ* chargeMatrices upper :=
        by rw [hx]
      _ = x := by
        rw [Matrix.vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, Matrix.vecMul_one]
  · intro hx
    calc
      x ᵥ* chargeMatrices upper⁻¹ = (x ᵥ* chargeMatrices upper) ᵥ* chargeMatrices upper⁻¹ :=
        by rw [hx]
      _ = x := by
        rw [Matrix.vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, Matrix.vecMul_one]

/-- Twice the odd 2-neighbor obtained by adjoining half of the distinguished
frame vector to the sublattice pairing evenly with that vector. -/
def doubledOddNeighbor : Set Row :=
  {x | ∃ a : Row, Even (B a fixedFrameVector) ∧
    ∃ n : ℤ, x = (2 : ℤ) • a + n • fixedFrameVector}

private theorem normalizer_maps_doubled_odd_neighbor (g : AddAut Row)
    (hg : g.toEquiv ∈ Subgroup.normalizer (Subgroup.zpowers upperChargePerm : Set (Equiv.Perm Row)))
    (hGram : ∀ a b : Row, B (g a) (g b) = B a b) {x : Row}
    (hx : x ∈ doubledOddNeighbor) : g x ∈ doubledOddNeighbor := by
  have hFixed := (upper_fixed_norm_twelve_iff fixedFrameVector).2 (Or.inl rfl)
  have hConjugate : g.toEquiv⁻¹ * upperChargePerm * g.toEquiv ∈
      Subgroup.zpowers upperChargePerm :=
    (Subgroup.mem_normalizer_iff''.mp hg upperChargePerm).mp (Subgroup.mem_zpowers _)
  have hImage : g.symm (upperChargePerm (g fixedFrameVector)) = fixedFrameVector :=
    smul_eq_self_of_mem_zpowers hConjugate
      ((upperChargePerm_fixed_iff _).2 hFixed.1)
  have hImageFixed : upperChargePerm (g fixedFrameVector) = g fixedFrameVector := by
    simpa using congrArg g hImage
  have hImageNorm : B (g fixedFrameVector) (g fixedFrameVector) = 12 :=
    (hGram _ _).trans hFixed.2
  have hSign := (upper_fixed_norm_twelve_iff (g fixedFrameVector)).1
    ⟨(upperChargePerm_fixed_iff _).1 hImageFixed, hImageNorm⟩
  obtain ⟨a, ha, n, rfl⟩ := hx
  have hEven : Even (B (g a) (g fixedFrameVector)) := by rwa [hGram]
  rcases hSign with h | h
  · rw [h] at hEven
    exact ⟨g a, hEven, n, by rw [map_add, map_zsmul, map_zsmul, h]⟩
  · have hNeg : B (g a) (-fixedFrameVector) = -B (g a) fixedFrameVector := by
      simp [bilinear_eq_dot, Matrix.mulVec_neg]
    rw [h, hNeg, even_neg] at hEven
    exact ⟨g a, hEven, -n, by rw [map_add, map_zsmul, map_zsmul, h, zsmul_neg, neg_zsmul]⟩

/-- Every integral isometry normalizing the cyclic upper action preserves
the doubled odd 2-neighbor. -/
theorem normalizer_preserves_doubled_odd_neighbor (g : AddAut Row)
    (hg : g.toEquiv ∈ Subgroup.normalizer (Subgroup.zpowers upperChargePerm : Set (Equiv.Perm Row)))
    (hGram : ∀ a b : Row, B (g a) (g b) = B a b) (x : Row) :
    g x ∈ doubledOddNeighbor ↔ x ∈ doubledOddNeighbor := by
  refine ⟨fun hx => ?_, normalizer_maps_doubled_odd_neighbor g hg hGram⟩
  have hInv : g.symm.toEquiv ∈ Subgroup.normalizer
      (Subgroup.zpowers upperChargePerm : Set (Equiv.Perm Row)) :=
    (Subgroup.normalizer _).inv_mem hg
  have hInvGram (a b : Row) : B (g.symm a) (g.symm b) = B a b := by
    simpa using (hGram (g.symm a) (g.symm b)).symm
  simpa using normalizer_maps_doubled_odd_neighbor g.symm hInv hInvGram hx

#print axioms upper_fixed_iff_existsUnique
#print axioms upper_fixed_saturated
#print axioms fixed_basis_gram
#print axioms fixed_frame_vector_pairing
#print axioms upper_fixed_norm_twelve_iff
#print axioms normalizer_preserves_doubled_odd_neighbor

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qUpperFixedLattice
