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

open Classical Matrix Polynomial

variable {V W V' W' : Type*} [Fintype V] [Fintype W] [Fintype V'] [Fintype W']

/-- The integer Laplacian characteristic polynomial of a disjoint sum is the
product of the child polynomials. -/
public theorem lapMatrix_charpoly_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G ⊕g H).lapMatrix ℤ).charpoly = (G.lapMatrix ℤ).charpoly * (H.lapMatrix ℤ).charpoly := by
  have hleft (v : V) :
      ((G ⊕g H).degree (.inl v) : ℤ) = (G.degree v : ℤ) := by
    simp [degree_eq_sum_if_adj, Fintype.sum_sum_type]
  have hright (w : W) :
      ((G ⊕g H).degree (.inr w) : ℤ) = (H.degree w : ℤ) := by
    simp [degree_eq_sum_if_adj, Fintype.sum_sum_type]
  have hblocks : (G ⊕g H).lapMatrix ℤ = fromBlocks (G.lapMatrix ℤ) 0 0 (H.lapMatrix ℤ) := by
    ext (i | i) (j | j) : 1
    all_goals simp [lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply, hleft, hright]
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
    rw [← hs, ← det_updateCol_smul]
    congr 1
    ext i
    simp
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

private theorem lapMatrix_compl_entry (G : SimpleGraph V) (i j : V) :
    Gᶜ.lapMatrix ℤ i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - G.lapMatrix ℤ i j := by
  by_cases hij : i = j
  · subst j
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have hdeg : G.degree i ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts i)
    simp [lapMatrix, degMatrix, degree_compl, Nat.cast_sub hdeg, Nat.cast_sub hcard]
  · by_cases hAdj : G.Adj i j <;>
      simp [hij, lapMatrix, degMatrix, adjMatrix_apply, compl_adj, hAdj]

private theorem rowSum_charmatrix_lapMatrix (G : SimpleGraph V) (i : V) :
    ∑ j, (G.lapMatrix ℤ).charmatrix i j = X := by
  have hs : ∑ j, G.lapMatrix ℤ i j = 0 := by
    simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℤ) i
  simp [charmatrix, ← Finset.sum_sub_distrib, ← map_sum, hs]

private theorem compl_charpoly_identity (G : SimpleGraph V) (a : V) :
    (X - C (Fintype.card V : ℤ)) * (Gᶜ.lapMatrix ℤ).charpoly =
      X * ((-1) ^ Fintype.card V *
        (G.lapMatrix ℤ).charpoly.comp (C (Fintype.card V : ℤ) - X)) := by
  let c : ℤ := Fintype.card V
  let f : ℤ[X] →+* ℤ[X] := compRingHom (C c - X)
  let A := -((G.lapMatrix ℤ).charmatrix.map f)
  have hA (i : V) : ∑ j, A i j = X - C c := by
    simp [A, ← Finset.sum_neg_distrib, ← map_sum, rowSum_charmatrix_lapMatrix,
      f, compRingHom, neg_sub]
  have hentry (i j : V) : (Gᶜ.lapMatrix ℤ).charmatrix i j = A i j + 1 := by
    by_cases hij : i = j
    · subst j
      simp [A, f, compRingHom, lapMatrix_compl_entry, c]
      ring
    · simp [A, f, compRingHom, hij, lapMatrix_compl_entry]
  have hdetA : A.det = (-1) ^ Fintype.card V * (G.lapMatrix ℤ).charpoly.comp (C c - X) := by
    rw [show A = -((G.lapMatrix ℤ).charmatrix.map f) from rfl, det_neg]
    rw [← RingHom.map_det f]
    rfl
  have h := det_mul_rowSum_of_add_const A (Gᶜ.lapMatrix ℤ).charmatrix a
    (X - C c) X 1 hA (rowSum_charmatrix_lapMatrix G) hentry
  rw [hdetA] at h
  exact h

/-- Complementation preserves equality of integer Laplacian characteristic
polynomials. Equality of the child polynomials already implies equal orders. -/
public theorem lapMatrix_charpoly_compl_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : (G.lapMatrix ℤ).charpoly = (G'.lapMatrix ℤ).charpoly) :
    (Gᶜ.lapMatrix ℤ).charpoly = (G'ᶜ.lapMatrix ℤ).charpoly := by
  have hc : Fintype.card V = Fintype.card V' := by
    simpa only [charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  cases isEmpty_or_nonempty V with
  | inl hV =>
    haveI : IsEmpty V' := Fintype.card_eq_zero_iff.mp (hc.symm.trans (Fintype.card_eq_zero))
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
    (hG : (G.lapMatrix ℤ).charpoly = (G'.lapMatrix ℤ).charpoly)
    (hH : (H.lapMatrix ℤ).charpoly = (H'.lapMatrix ℤ).charpoly) :
    ((Gᶜ ⊕g Hᶜ)ᶜ.lapMatrix ℤ).charpoly = ((G'ᶜ ⊕g H'ᶜ)ᶜ.lapMatrix ℤ).charpoly := by
  apply lapMatrix_charpoly_compl_eq
  rw [lapMatrix_charpoly_sum, lapMatrix_charpoly_sum,
    lapMatrix_charpoly_compl_eq hG, lapMatrix_charpoly_compl_eq hH]

end SimpleGraph
