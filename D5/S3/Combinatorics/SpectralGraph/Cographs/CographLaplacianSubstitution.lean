/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographLaplacianSubstitution
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Laplacian polynomial preservation under disjoint union and join. -/

module

import OmegaBuild.Commands
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# Laplacian characteristic polynomials at union and join nodes

The disjoint sum gives a product of characteristic polynomials. For joins,
complementation uses the constant line of the Laplacian. Replacing one column
by the sum of all columns makes that line available directly in the determinant
over ℤ[X], including when zero is a multiple root.

This is the polynomial step of the cotree substitution for Manna, Mandal and
Tura, Open Problem 14.7 (issue #35187).
-/

compile_only_with_mathlib

namespace SimpleGraph

open Matrix Polynomial

variable {V W V' W' : Type*} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
variable [DecidableEq V] [DecidableEq W] [DecidableEq V'] [DecidableEq W']

/-- The integer Laplacian characteristic polynomial of a disjoint sum is the
product of the child polynomials. -/
public theorem lapMatrix_charpoly_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    ((G ⊕g H).lapMatrix ℤ).charpoly = (G.lapMatrix ℤ).charpoly * (H.lapMatrix ℤ).charpoly := by
  have hleft (v : V) :
      ((G ⊕g H).neighborSet (.inl v)).ncard = (G.neighborSet v).ncard := by
    rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hright (w : W) :
      ((G ⊕g H).neighborSet (.inr w)).ncard = (H.neighborSet w).ncard := by
    rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hblocks : (G ⊕g H).lapMatrix ℤ = fromBlocks (G.lapMatrix ℤ) 0 0 (H.lapMatrix ℤ) := by
    ext (i | i) (j | j) : 1
    all_goals simp [lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply, ← ncard_neighborSet,
      hleft, hright]
  rw [hblocks, charpoly_fromBlocks_zero₂₁]

/-- When two matrices differ by the same constant in every entry, replacing
one column by ones gives equal determinants by column addition. Their
original determinants differ by the corresponding row-sum factors. -/
private theorem det_mul_rowSum_of_add_const {R : Type*} [CommRing R]
    (A B : Matrix V V R) (a : V) (s t k : R)
    (hA : ∀ i, ∑ j, A i j = s) (hB : ∀ i, ∑ j, B i j = t)
    (h : ∀ i j, B i j = A i j + k) :
    s * B.det = t * A.det := by
  have normalize (M : Matrix V V R) (r : R) (hM : ∀ i, ∑ j, M i j = r) :
      M.det = r * (M.updateCol a (fun _ => 1)).det := by
    have hs := det_updateCol_sum M a (fun _ => (1 : R))
    simp only [one_smul, hM] at hs
    have hr : (fun _ : V => r) = r • (fun _ : V => (1 : R)) := by
      funext i
      simp
    rw [← hs, hr, det_updateCol_smul]
  have hdet : (B.updateCol a (fun _ => 1)).det = (A.updateCol a (fun _ => 1)).det := by
    rw [← det_transpose, ← det_transpose (A.updateCol a _)]
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = a then 0 else k) a
    · simp
    · intro i j
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, updateCol_ne, h, add_comm]
  rw [normalize A s hA, normalize B t hB, hdet]
  ring

private theorem lapMatrix_compl_entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    Gᶜ.lapMatrix ℤ i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - G.lapMatrix ℤ i j := by
  by_cases hij : i = j
  · subst j
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hdeg : G.degree i ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts i)
    simp [lapMatrix, degMatrix, degree_compl, Nat.cast_sub hdeg, Nat.cast_sub hcard]
  · by_cases hAdj : G.Adj i j <;>
      simp [hij, lapMatrix, degMatrix, adjMatrix_apply, compl_adj, hAdj]

private theorem rowSum_charmatrix (M : Matrix V V ℤ) (i : V)
    (hs : ∑ j, M i j = 0) : ∑ j, M.charmatrix i j = X := by
  simp only [charmatrix, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.scalar_apply]
  rw [Finset.sum_sub_distrib, ← map_sum, hs, map_zero, sub_zero]
  simp [diagonal_apply]

/-- Reflection on the quotient by the constant line gives a polynomial identity
for row-sum-zero matrices related by a scalar shift and a constant matrix. -/
public theorem reflected_charpoly_identity (M N : Matrix V V ℤ) (a : V) (c k : ℤ)
    (hM : ∀ i, ∑ j, M i j = 0) (hN : ∀ i, ∑ j, N i j = 0)
    (hMN : ∀ i j, N i j = (if i = j then c else 0) - k - M i j) :
    (X - C c) * N.charpoly =
      X * ((-1) ^ Fintype.card V * M.charpoly.comp (C c - X)) := by
  let f : ℤ[X] →+* ℤ[X] := compRingHom (C c - X)
  let A := -(M.charmatrix.map f)
  have hfC (x : ℤ) : f (C x) = C x := C_comp
  have hfX : f X = C c - X := X_comp
  have hA (i : V) : ∑ j, A i j = X - C c := by
    simp only [A, Matrix.neg_apply, Matrix.map_apply]
    rw [Finset.sum_neg_distrib, ← map_sum, rowSum_charmatrix M i (hM i), hfX, neg_sub]
  have hentry (i j : V) : N.charmatrix i j = A i j + C k := by
    by_cases hij : i = j
    · subst j
      simp only [A, Matrix.neg_apply, Matrix.map_apply, charmatrix_apply_eq, map_sub, hfX, hfC,
        hMN, ite_true, map_one]
      ring
    · simp only [A, Matrix.neg_apply, Matrix.map_apply, charmatrix_apply_ne _ _ _ hij, map_neg,
        hfC, neg_neg, hMN, ite_eq_right hij, map_sub, map_zero, map_one]
      ring
  have hdetA : A.det = (-1) ^ Fintype.card V * M.charpoly.comp (C c - X) := by
    rw [show A = -(M.charmatrix.map f) from rfl, det_neg]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det f]
    rfl
  have h := det_mul_rowSum_of_add_const A N.charmatrix a
    (X - C c) X (C k) hA (fun i => rowSum_charmatrix N i (hN i)) hentry
  rw [hdetA] at h
  simpa only [charpoly] using h

/-- Complement reflection with the constant-line factors kept explicit. -/
public theorem compl_charpoly_identity (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (X - C (Fintype.card V : ℤ)) * (Gᶜ.lapMatrix ℤ).charpoly =
      X * ((-1) ^ Fintype.card V *
        (G.lapMatrix ℤ).charpoly.comp (C (Fintype.card V : ℤ) - X)) :=
  reflected_charpoly_identity (G.lapMatrix ℤ) (Gᶜ.lapMatrix ℤ) a _ 1
    (fun i => by simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℤ) i)
    (fun i => by simpa [mulVec, dotProduct] using congrFun (Gᶜ.lapMatrix_mulVec_one_eq_zero ℤ) i)
    (lapMatrix_compl_entry G)

/-- Complementation preserves equality of integer Laplacian characteristic
polynomials. Equality of the child polynomials already implies equal orders. -/
public theorem lapMatrix_charpoly_compl_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : (G.lapMatrix ℤ).charpoly = (G'.lapMatrix ℤ).charpoly) :
    (Gᶜ.lapMatrix ℤ).charpoly = (G'ᶜ.lapMatrix ℤ).charpoly := by
  have hc : Fintype.card V = Fintype.card V' := by
    simpa only [charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have : IsEmpty V' := Fintype.card_eq_zero_iff.mp (hc.symm.trans Fintype.card_eq_zero)
    simp [charpoly]
  | inr hV =>
    have hpos : 0 < Fintype.card V' := hc ▸ Fintype.card_pos
    have ⟨b⟩ := Fintype.card_pos_iff.mp hpos
    have hG := compl_charpoly_identity G hV.some
    have hG' := compl_charpoly_identity G' b
    rw [hc, h] at hG
    apply mul_left_cancel₀ (a := X - C (Fintype.card V' : ℤ)) _ (hG.trans hG'.symm)
    intro hz
    have hz' := congrArg (fun p : ℤ[X] => p.coeff 1) hz
    simp [coeff_sub] at hz'

/-- Replacing either or both children of a graph join by Laplacian-cospectral
graphs preserves the integer Laplacian characteristic polynomial. The join
of two graphs is expressed as the complement of the disjoint sum of their
complements. -/
public theorem lapMatrix_charpoly_join_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel H.Adj] [DecidableRel H'.Adj]
    [DecidableRel (Gᶜ ⊕g Hᶜ).Adj] [DecidableRel (G'ᶜ ⊕g H'ᶜ).Adj]
    (hG : (G.lapMatrix ℤ).charpoly = (G'.lapMatrix ℤ).charpoly)
    (hH : (H.lapMatrix ℤ).charpoly = (H'.lapMatrix ℤ).charpoly) :
    ((Gᶜ ⊕g Hᶜ)ᶜ.lapMatrix ℤ).charpoly = ((G'ᶜ ⊕g H'ᶜ)ᶜ.lapMatrix ℤ).charpoly := by
  have hsum : ((Gᶜ ⊕g Hᶜ).lapMatrix ℤ).charpoly = ((G'ᶜ ⊕g H'ᶜ).lapMatrix ℤ).charpoly :=
    (lapMatrix_charpoly_sum Gᶜ Hᶜ).trans <|
      (congrArg₂ (· * ·) (lapMatrix_charpoly_compl_eq hG) (lapMatrix_charpoly_compl_eq hH)).trans
        (lapMatrix_charpoly_sum G'ᶜ H'ᶜ).symm
  exact lapMatrix_charpoly_compl_eq (G := Gᶜ ⊕g Hᶜ) (G' := G'ᶜ ⊕g H'ᶜ) hsum

end SimpleGraph
