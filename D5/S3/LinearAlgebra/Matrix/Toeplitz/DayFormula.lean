/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Day's determinant expansion with repeated poles and a balanced numerator. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.CoefficientAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

/-! Resultant normalization of the denominator coefficient map. -/

open Polynomial Matrix
open scoped Polynomial BigOperators

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- A modular inverse of the outer denominator ensures a nonzero resultant.
Padding the degree bound does not change the resultant of a monic polynomial. -/
private theorem resultant_ne_zero_of_inverse {s t : ℕ} {u v b : K[X]}
    (hu : u.Monic) (hs : u.natDegree = s) (hv : v.natDegree ≤ t)
    (hb : u ∣ b * v - 1) : u.resultant v s t ≠ 0 := by
  obtain ⟨a, ha⟩ := hb
  have hc : IsCoprime u v := ⟨-a, b, by linear_combination ha⟩
  have hn := isUnit_iff_ne_zero.mp ((Polynomial.isUnit_resultant_iff_isCoprime hu).2 hc)
  rw [← hs, ← Nat.add_sub_of_le hv, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    coeff_natDegree, hu.leadingCoeff, one_pow, one_mul]
  exact hn

/-- The coefficients of multiplication by the outer denominator in the
quotient by the monic inner denominator have determinant `Res(u,v)`. -/
private theorem det_remainderMultiplication {s t : ℕ} {u v : K[X]} (hu : u.Monic)
    (hs : u.natDegree = s) (hv : v.natDegree ≤ t) :
    (coeffMatrix (fun i : Fin s => (i : ℕ)) (fun j : Fin s => (v * X ^ (j : ℕ)) %ₘ u)).det =
      u.resultant v s t := by
  have hw (i : Fin s) : (v * X ^ (i : ℕ)).degree < (↑(s+t) : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    have h := natDegree_mul_le (p := v) (q := X ^ (i : ℕ))
    rw [natDegree_X_pow] at h
    have hi := i.isLt
    exact_mod_cast (show (v * X ^ (i : ℕ)).natDegree < s+t by omega)
  have h := det_append_multiple_columns hu hs (t := t) (fun j : Fin s => v * X ^ (j : ℕ)) 1 hw
  simp only [map_one, one_mul, one_pow, mul_one] at h
  rw [← h, resultant, ← Matrix.det_submatrix_equiv_self (degreeIndex s t)]
  congr 1
  ext i j
  cases j with
  | inl j =>
    simp only [coeffMatrix, Sum.elim_inl, degreeIndex, Matrix.submatrix_apply, sylvester,
      Matrix.of_apply, finSumFinEquiv_apply_left, Fin.addCases_left, Set.mem_Icc,
      coeff_mul_X_pow']
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact False.elim (h₁ h₂.1)
    · rfl
  | inr j =>
    simp only [coeffMatrix, Sum.elim_inr, degreeIndex, Matrix.submatrix_apply, sylvester,
      Matrix.of_apply, finSumFinEquiv_apply_right, Fin.addCases_right, Set.mem_Icc,
      coeff_mul_X_pow']
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact False.elim (h₁ h₂.1)
    · rfl

/-- Truncated multiplication by a polynomial is lower triangular. -/
private theorem det_truncated_multiplication (v : K[X]) (n : ℕ) :
    (coeffMatrix (fun i : Fin n => (i : ℕ)) (fun j : Fin n => v * X ^ (j : ℕ))).det =
    v.coeff 0 ^ n := by
  let M := coeffMatrix (fun i : Fin n => (i : ℕ)) (fun j : Fin n => v * X ^ (j : ℕ))
  have h : M.IsLowerTriangular := by
    intro i j hij
    change (v * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le_of_lt (show (i : ℕ) < j from hij))]
  rw [det_of_isLowerTriangular M h]
  simp [M, coeffMatrix, coeff_mul_X_pow']

/-- Monic division by `u` and truncation of its quotient evaluate the
denominator determinant for every choice of block sizes. -/
theorem det_denominatorColumns {s n t : ℕ} {u v : K[X]} (hu : u.Monic)
    (hs : u.natDegree = s) (hv : v.natDegree ≤ t) :
    (coeffMatrix toeplitzDegree
      (toeplitzColumns (s := s) (n := n) (t := t) u v (u*v))).det =
        u.resultant v s t * v.coeff 0 ^ n := by
  let e : (Fin s ⊕ (Fin n ⊕ Fin t)) ≃ Fin s ⊕ Fin (n+t) := Equiv.sumCongr (Equiv.refl _) (degreeIndex n t)
  let p := toeplitzColumns (s := s) (n := n) (t := t) u v (u*v)
  let p' := p ∘ e.symm
  have hdeg (j : Fin s ⊕ (Fin n ⊕ Fin t)) : (p j).degree < (↑(s+(n+t)) : WithBot ℕ) := by
    have hnat : (p j).natDegree < s+(n+t) := by
      rcases j with j | (j | j)
      · have h := natDegree_mul_le (p := v) (q := X ^ (j : ℕ))
        rw [natDegree_X_pow] at h
        have hj := j.isLt
        change (v * X ^ (j : ℕ)).natDegree < _
        omega
      · have h := natDegree_mul_le (p := u*v) (q := X ^ (j : ℕ))
        rw [natDegree_X_pow] at h
        have huv := natDegree_mul_le (p := u) (q := v)
        have hj := j.isLt
        change ((u*v) * X ^ (j : ℕ)).natDegree < _
        omega
      · have h := natDegree_mul_le (p := u) (q := X ^ (n + (j : ℕ)))
        rw [natDegree_X_pow] at h
        have hj := j.isLt
        change (u * X ^ (n + (j : ℕ))).natDegree < _
        omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hnat)
  have hcoeff : (coeffMatrix (fun i => (degreeIndex s (n+t) i : ℕ)) p').submatrix e e =
      coeffMatrix toeplitzDegree p := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [coeffMatrix, p', e, Equiv.sumCongr, toeplitzDegree, degreeIndex, Function.comp_def]
  rw [← hcoeff, det_submatrix_equiv_self,
    det_coeffMatrix_division hu hs p' (fun j => hdeg (e.symm j)),
    ← det_submatrix_equiv_self e]
  let Rm := coeffMatrix (fun i : Fin s => (i : ℕ)) (fun j : Fin s => (v * X ^ (j : ℕ)) %ₘ u)
  let Qm := coeffMatrix (fun i : Fin n ⊕ Fin t =>
    (degreeIndex n t i : ℕ)) (fun j : Fin s => (v * X ^ (j : ℕ)) /ₘ u)
  let G := coeffMatrix (fun i : Fin n => (i : ℕ)) (fun j : Fin n => v * X ^ (j : ℕ))
  let B := coeffMatrix (fun i : Fin t => n + (i : ℕ)) (fun j : Fin n => v * X ^ (j : ℕ))
  have hmid (j : Fin n) : p (Sum.inr (Sum.inl j)) = u * (v * X ^ (j : ℕ)) := by
    simp [p, toeplitzColumns, mul_assoc]
  have hlast (j : Fin t) : p (Sum.inr (Sum.inr j)) = u * X ^ (n + (j : ℕ)) := rfl
  have hform : (Matrix.of fun (i j : Fin s ⊕ Fin (n+t)) => match i with
      | .inl a => ((p' j) %ₘ u).coeff a
      | .inr b => ((p' j) /ₘ u).coeff b).submatrix e e =
      fromBlocks Rm 0 Qm (fromBlocks G 0 B 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, p', Function.comp_apply, e.symm_apply_apply]
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · rfl
    · simp [e, Equiv.sumCongr, hmid, (modByMonic_eq_zero_iff_dvd hu).2 (dvd_mul_right u (v * X ^ (j : ℕ)))]
    · simp [e, Equiv.sumCongr, hlast, (modByMonic_eq_zero_iff_dvd hu).2 (dvd_mul_right u (X ^ (n + (j : ℕ))))]
    · rfl
    · simp [e, Equiv.sumCongr, degreeIndex, hmid, mul_divByMonic_cancel_left _ hu, G, coeffMatrix]
    · have hne : (i : ℕ) ≠ n + (j : ℕ) := by have := i.isLt; omega
      simp [e, Equiv.sumCongr, degreeIndex, hlast, mul_divByMonic_cancel_left _ hu, coeff_X_pow, hne]
    · rfl
    · simp [e, Equiv.sumCongr, degreeIndex, hmid, mul_divByMonic_cancel_left _ hu, B, coeffMatrix]
    · simp [e, Equiv.sumCongr, degreeIndex, hlast, mul_divByMonic_cancel_left _ hu, coeff_X_pow,
        Matrix.one_apply, Fin.ext_iff]
  calc
    _ = (fromBlocks Rm 0 Qm (fromBlocks G 0 B 1)).det := by
      convert congrArg Matrix.det hform using 1
      congr 1
      ext i j
      rcases i with i | (i | i) <;> rfl
    _ = _ := by
      rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_one, mul_one,
        det_remainderMultiplication hu hs hv, det_truncated_multiplication]

end RationalToeplitz

end

section

/-! The numerator determinant with both boundary blocks before the middle. -/

open Polynomial Matrix
open scoped Polynomial

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- Boundary columns modulo a monic numerator. The second block is shifted
by the Toeplitz size. -/
noncomputable def boundaryColumns {s t : ℕ} (n : ℕ) (u v : K[X]) :
    Fin (s+t) → K[X] :=
  fun j => ((degreeIndex s t).symm j).elim
    (fun a : Fin s => v * X ^ (a : ℕ)) (fun b : Fin t => (X ^ n * u) * X ^ (b : ℕ))

/-- In the order `(A,B,f)`, the numerator polynomial determinant is
`c^n` times the determinant on the boundary remainders modulo `q`. -/
private theorem det_orderedNumerator {s t n : ℕ} {u v q : K[X]}
    (hu : u.natDegree ≤ s) (hv : v.natDegree ≤ t)
    (hq : q.Monic) (hqd : q.natDegree = s+t) (c : K) :
    (coeffMatrix (fun i => (degreeIndex (s+t) n i : ℕ))
      (Sum.elim (boundaryColumns (s := s) (t := t) n u v)
        (fun j : Fin n => q * (C c * X ^ (j : ℕ))))).det =
      (coeffMatrix (fun i : Fin (s+t) => (i : ℕ)) (fun j =>
        boundaryColumns (s := s) (t := t) n u v j %ₘ q)).det * c^n := by
  apply det_append_multiple_columns hq hqd
  intro i
  obtain ⟨i, rfl⟩ := (degreeIndex s t).surjective i
  rcases i with i | i
  · have h := natDegree_mul_le (p := v) (q := X ^ (i : ℕ))
    rw [natDegree_X_pow] at h
    simp only [boundaryColumns, Equiv.symm_apply_apply, Sum.elim_inl]
    apply degree_le_natDegree.trans_lt
    have hi := i.isLt
    exact_mod_cast (show (v * X ^ (i : ℕ)).natDegree < s+t+n by omega)
  · have h₁ := natDegree_mul_le (p := X ^ n) (q := u)
    have h₂ := natDegree_mul_le (p := X ^ n * u) (q := X ^ (i : ℕ))
    rw [natDegree_X_pow] at h₁ h₂
    simp only [boundaryColumns, Equiv.symm_apply_apply, Sum.elim_inr]
    apply degree_le_natDegree.trans_lt
    have hi := i.isLt
    exact_mod_cast (show ((X ^ n * u) * X ^ (i : ℕ)).natDegree < s+t+n by omega)

end RationalToeplitz

end

section

/-! Row multilinearity and the subset expansion of a weighted Vandermonde.
The determinant minors use the same grouping as the independent
confluent Vandermonde analysis for issue #40435. -/

open scoped BigOperators
open Finset Matrix

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- Two consecutive blocks of power columns, each with its own row weight. -/
def weightedVandermonde {s t : ℕ} (y l r : Fin (s+t) → K) :
    Matrix (Fin (s+t)) (Fin (s+t)) K :=
  Matrix.of fun i j => match (degreeIndex s t).symm j with
    | .inl a => l i * y i ^ (a : ℕ)
    | .inr b => r i * y i ^ (b : ℕ)

private def splitRows {s k : ℕ} (y l r : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) :
    Matrix (Fin (s+k)) (Fin (s+k)) K := by
  classical
  exact Matrix.of fun i j => match (degreeIndex s k).symm j with
    | .inl a => if i ∉ S then l i * y i ^ (a : ℕ) else 0
    | .inr b => if i ∈ S then r i * y i ^ (b : ℕ) else 0

private theorem det_vandermonde_split {R : Type*} [CommRing R] {s k : ℕ}
    (y : Fin (s + k) → R) :
    (vandermonde y).det =
      (vandermonde (fun i : Fin s => y (Fin.castAdd k i))).det *
      (vandermonde (fun j : Fin k => y (Fin.natAdd s j))).det *
      ∏ j : Fin k, ∏ i : Fin s, (y (Fin.natAdd s j) - y (Fin.castAdd k i)) := by
  simp only [det_vandermonde, ← filter_lt_eq_Ioi, Finset.prod_filter]
  rw [Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  have hleft (i : Fin s) (j : Fin k) : (i : ℕ) < s + (j : ℕ) := by omega
  have hright (i : Fin s) (j : Fin k) : ¬s + (j : ℕ) < (i : ℕ) := by omega
  simp only [hleft, hright, ite_true, ite_false, Finset.prod_const_one,
    one_mul, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin k)))
    (f := fun i j => y (Fin.natAdd s j) - y (Fin.castAdd k i))]
  ac_rfl

private theorem det_splitRows_eq_zero {s k : ℕ} (y : Fin (s+k) → K)
    (l r : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) (hS : S.card ≠ k) : (splitRows (s := s) (k := k) y l r S).det = 0 := by
  classical
  let e : Fin s ⊕ Fin k ≃ Fin (s+k) := finSumFinEquiv
  rw [det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra h
  have hentry (j : Fin (s+k)) : splitRows (s := s) (k := k) y l r S (σ j) j ≠ 0 := by
    intro hz
    exact h (mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun i => splitRows y l r S (σ i) i) (Finset.mem_univ j) hz))
  have hl (b : Fin s) : σ (e (.inl b)) ∈ Sᶜ := by
    have hn := hentry (e (.inl b))
    by_contra hb
    have hb' : σ (e (.inl b)) ∈ S := by simpa using hb
    exact hn (by simp only [splitRows, Matrix.of_apply, show (degreeIndex s k).symm (e (.inl b)) = Sum.inl b from e.symm_apply_apply _, ite_eq_right (not_not_intro hb')])
  have hr (b : Fin k) : σ (e (.inr b)) ∈ S := by
    have hn := hentry (e (.inr b))
    by_contra hb
    exact hn (by simp only [splitRows, Matrix.of_apply, show (degreeIndex s k).symm (e (.inr b)) = Sum.inr b from e.symm_apply_apply _, ite_eq_right hb])
  have hs := Fintype.card_le_of_injective
    (fun b : Fin s => (⟨σ (e (.inl b)), hl b⟩ : ↥Sᶜ))
    (fun a b h => Sum.inl.inj (e.injective (σ.injective (congrArg Subtype.val h))))
  have hk := Fintype.card_le_of_injective
    (fun b : Fin k => (⟨σ (e (.inr b)), hr b⟩ : ↥S))
    (fun a b h => Sum.inr.inj (e.injective (σ.injective (congrArg Subtype.val h))))
  have hs' : s ≤ Sᶜ.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using hs
  have hk' : k ≤ S.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using hk
  have hsum := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at hsum
  exact hS (by omega)

private theorem det_splitRows_mul_cross {s k : ℕ} (y l r : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) (hS : S.card = k) :
    (∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j)) * (splitRows (s := s) (k := k) y l r S).det =
      (vandermonde y).det * ((∏ j ∈ Sᶜ, l j) * ∏ i ∈ S, r i) := by
  classical
  let e : Fin s ⊕ Fin k ≃ Fin (s+k) := degreeIndex s k
  have hs : Sᶜ.card = s := by simp [Finset.card_compl, hS]
  let L : Fin s ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hs)).symm
  let R : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hS)).symm
  let g₁ : ↥S ≃ {i // i ∉ Sᶜ} := Equiv.subtypeEquivRight (by simp)
  let g : Fin s ⊕ Fin k ≃ Fin (s+k) :=
    (Equiv.sumCongr L (R.trans g₁)).trans (Equiv.sumCompl (fun i => i ∈ Sᶜ))
  let σ : Equiv.Perm (Fin (s+k)) := e.symm.trans g
  let V₀ : Matrix (Fin s) (Fin s) K := vandermonde fun i => y (L i)
  let V₁ : Matrix (Fin k) (Fin k) K := vandermonde fun i => y (R i)
  have hg₀ (i : Fin s) : g (.inl i) = (L i : Fin (s+k)) := rfl
  have hg₁ (i : Fin k) : g (.inr i) = (R i : Fin (s+k)) := rfl
  have hblocks : (splitRows (s := s) (k := k) y l r S).submatrix g e =
      fromBlocks (Matrix.of (fun i j => l (L i) * V₀ i j)) 0 0
        (Matrix.of (fun i j => r (R i) * V₁ i j)) := by
    ext i j
    have hmem (i : Fin s) : (L i : Fin (s+k)) ∉ S := Finset.mem_compl.mp (L i).property
    rcases i with i | i <;> rcases j with j | j <;>
      simp [splitRows, e, degreeIndex, hg₀, hg₁, V₀, V₁, vandermonde_apply, hmem]
  have hlprod : (∏ i : Fin s, l (L i)) = ∏ j ∈ Sᶜ, l j := by
    conv_rhs => rw [← Finset.prod_coe_sort]
    exact Fintype.prod_equiv L _ _ (fun _ => rfl)
  have hrprod : (∏ i : Fin k, r (R i)) = ∏ j ∈ S, r j := by
    conv_rhs => rw [← Finset.prod_coe_sort]
    exact Fintype.prod_equiv R _ _ (fun _ => rfl)
  have hdet : ((splitRows (s := s) (k := k) y l r S).submatrix g e).det =
      (V₀.det * V₁.det) * ((∏ j ∈ Sᶜ, l j) * ∏ i ∈ S, r i) := by
    rw [hblocks, det_fromBlocks_zero₂₁, det_mul_column, det_mul_column, hlprod, hrprod]
    ac_rfl
  have hv : vandermonde (y ∘ σ) = (vandermonde y).submatrix σ id := rfl
  have hcross : (vandermonde (y ∘ σ)).det =
      V₀.det * V₁.det * ∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j) := by
    rw [det_vandermonde_split]
    have hL (i : Fin s) : σ (Fin.castAdd k i) = (L i : Fin (s+k)) := by
      simpa [σ, e, degreeIndex, ← finSumFinEquiv_apply_left] using hg₀ i
    have hR (i : Fin k) : σ (Fin.natAdd s i) = (R i : Fin (s+k)) := by
      simpa [σ, e, degreeIndex, ← finSumFinEquiv_apply_right] using hg₁ i
    simp only [Function.comp_apply, hL, hR]
    congr 1
    conv_rhs => rw [← Finset.prod_coe_sort]
    apply Fintype.prod_equiv R
    intro i
    conv_rhs => rw [← Finset.prod_coe_sort]
    exact Fintype.prod_equiv L _ _ (fun _ => rfl)
  have hperm : ((splitRows (s := s) (k := k) y l r S).submatrix g e).det =
        (Equiv.Perm.sign σ : K) * (splitRows (s := s) (k := k) y l r S).det := by
    rw [← det_permute σ]
    convert det_submatrix_equiv_self e ((splitRows (s := s) (k := k) y l r S).submatrix σ id) using 2
    ext i j
    simp [Matrix.submatrix, σ]
  have hsign : (Equiv.Perm.sign σ : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  apply mul_left_cancel₀ hsign
  rw [← mul_assoc, mul_comm (Equiv.Perm.sign σ : K), mul_assoc, ← hperm,
    hdet, ← mul_assoc, mul_comm _ (V₀.det * V₁.det), ← hcross, hv, det_permute]
  ring

private theorem det_weightedVandermonde_eq_sum {s k : ℕ} (y l r : Fin (s+k) → K) :
    (weightedVandermonde (s := s) (t := k) y l r).det =
      ∑ S ∈ (univ : Finset (Fin (s+k))).powersetCard k, (splitRows (s := s) (k := k) y l r S).det := by
  classical
  let A := splitRows (s := s) (k := k) y l r ∅
  let B := splitRows (s := s) (k := k) y l r univ
  have hAB : weightedVandermonde (s := s) (t := k) y l r = A + B := by
    ext i j
    simp only [weightedVandermonde, degreeIndex, Matrix.add_apply, A, B, splitRows, Matrix.of_apply]
    cases hj : (finSumFinEquiv.symm j : Fin s ⊕ Fin k) <;> simp
  have hsplit (S : Finset (Fin (s+k))) : S.piecewise B A = splitRows (s := s) (k := k) y l r S := by
    funext i j
    simp only [Finset.piecewise, A, B, splitRows, degreeIndex, Matrix.of_apply]
    cases hj : (finSumFinEquiv.symm j : Fin s ⊕ Fin k) <;> by_cases hi : i ∈ S <;> simp [hi, hj]
  rw [hAB, add_comm A B]
  have hadd := (detRowAlternating (n := Fin (s+k)) (R := K)).map_add_univ
    (fun i => B i) (fun i => A i)
  change (B + A).det = ∑ S : Finset (Fin (s+k)), Matrix.det (S.piecewise B A) at hadd
  rw [hadd]
  simp_rw [hsplit]
  rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin (s+k)) => S.card = k)
    (fun S _ h => not_not.mp (fun hs => h (det_splitRows_eq_zero (s := s) (k := k) y l r S hs)))]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

/-- The determinant quotient has the signed cross-difference subset
expansion for arbitrary weights. No weight is required to be nonzero. -/
private theorem weightedVandermonde_quotient_eq_sum {s k : ℕ} (y l r : Fin (s+k) → K)
    (hy : Function.Injective y) :
    (vandermonde y).det⁻¹ * (weightedVandermonde (s := s) (t := k) y l r).det =
      ∑ S ∈ (univ : Finset (Fin (s+k))).powersetCard k,
        ((∏ j ∈ Sᶜ, l j) * ∏ i ∈ S, r i) / (∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j)) := by
  classical
  rw [det_weightedVandermonde_eq_sum, mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  let a : K := ∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_compl.mp hj) (hy h ▸ hi)
  have hv := det_vandermonde_ne_zero_iff.mpr hy
  have he := det_splitRows_mul_cross (s := s) (k := k) y l r S (Finset.mem_powersetCard.mp hS).2
  change a * (splitRows (s := s) (k := k) y l r S).det = _ at he
  rw [div_eq_mul_inv]
  apply mul_left_cancel₀ ha
  calc
    _ = (vandermonde y).det⁻¹ * (a * (splitRows (s := s) (k := k) y l r S).det) := by ring
    _ = (∏ j ∈ Sᶜ, l j) * ∏ i ∈ S, r i := by
      rw [he, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
    _ = _ := by
      change _ = a * (_ * a⁻¹)
      rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]

end RationalToeplitz

end

section

/-! The coefficient-space determinant identity and its distinct-root sum. -/

open Polynomial Matrix Finset
open scoped Polynomial BigOperators

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- The polynomial numerator determinant in natural coefficient order is the
determinant in boundary-first order, with the sign of the block permutation. -/
private theorem det_numerator_reorder {s n t : ℕ} (u v q : K[X]) (c : K) :
    (coeffMatrix toeplitzDegree
      (toeplitzColumns (s := s) (n := n) (t := t) u v (C c * q))).det =
    (-1 : K) ^ (n*t) *
      (coeffMatrix (fun i => (degreeIndex (s+t) n i : ℕ))
        (Sum.elim (boundaryColumns (s := s) (t := t) n u v)
          (fun j : Fin n => q * (C c * X ^ (j : ℕ))))).det := by
  let e := orderedTriple s n t
  let k := (degreeIndex (s+t) n).trans (finCongr (show (s+t)+n = s+(n+t) by omega))
  let P := toeplitzColumns (s := s) (n := n) (t := t) u v (C c * q)
  let Q := Sum.elim (boundaryColumns (s := s) (t := t) n u v)
    (fun j : Fin n => q * (C c * X ^ (j : ℕ)))
  let A := coeffMatrix (fun i : Fin (s+(n+t)) => (i : ℕ)) (P ∘ e.symm)
  let B := coeffMatrix (fun i : Fin (s+(n+t)) => (i : ℕ)) (Q ∘ k.symm)
  let σ := swapMiddleLast s n t
  have hA : A.submatrix e e = coeffMatrix toeplitzDegree P := by
    ext i j
    simp only [Matrix.submatrix_apply, A, coeffMatrix, Function.comp_apply, Equiv.symm_apply_apply]
    rcases i with i | (i | i) <;> rfl
  have hB : B.submatrix k k = coeffMatrix (fun i => (degreeIndex (s+t) n i : ℕ)) Q := by
    ext i j
    simp only [Matrix.submatrix_apply, B, coeffMatrix, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have hperm : A = B.submatrix id σ := by
    ext i j
    obtain ⟨j, rfl⟩ := e.surjective j
    have hcols (x : Fin s ⊕ (Fin n ⊕ Fin t)) :
        k.symm (σ (e x)) =
          (Equiv.sumCongr (degreeIndex s t) (Equiv.refl (Fin n)))
            (reorderBlocks (Fin s) (Fin n) (Fin t) x) := by
      change k.symm ((e.symm.trans
        ((reorderBlocks (Fin s) (Fin n) (Fin t)).trans (reorderedTriple s n t))) (e x)) = _
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      change k.symm (k (((degreeIndex s t).sumCongr (Equiv.refl (Fin n)))
        (reorderBlocks (Fin s) (Fin n) (Fin t) x))) = _
      exact k.symm_apply_apply _
    simp only [A, B, coeffMatrix, Matrix.submatrix_apply, id_eq,
      Function.comp_apply, Equiv.symm_apply_apply, hcols]
    congr 1
    rcases j with j | (j | j)
    · simp [P, Q, boundaryColumns, reorderBlocks, toeplitzColumns]
    · simp [P, Q, reorderBlocks, toeplitzColumns]
      ac_rfl
    · simp [P, Q, boundaryColumns, reorderBlocks, toeplitzColumns, pow_add]
      ac_rfl
  rw [← hA, ← hB, det_submatrix_equiv_self, det_submatrix_equiv_self,
    hperm, det_permute', show σ.sign = (-1 : ℤˣ) ^ (n*t) from sign_swapMiddleLast s n t]
  norm_cast

/-- Balanced or unbalanced coefficient-space formula. The quotient by the
resultant is valid at repeated numerator roots and repeated roots of each
separate denominator polynomial. -/
private theorem det_rationalToeplitz_eq_remainders {s n t : ℕ} {u v q b : K[X]}
    (hu : u.Monic) (hs : u.natDegree = s) (hv : v.coeff 0 ≠ 0)
    (hb : u ∣ b * v - 1) (hvd : v.natDegree ≤ t)
    (hq : q.Monic) (hqd : q.natDegree = s+t) (c : K) :
    (Matrix.of fun i j : Fin n => rationalCoeff u v b (C c * q) ((i : ℤ) - (j : ℤ))).det =
      ((-1 : K) ^ (n*t) * c^n *
        (coeffMatrix (fun i : Fin (s+t) => (i : ℕ)) (fun j =>
          boundaryColumns (s := s) (t := t) n u v j %ₘ q)).det) /
      (u.resultant v s t * v.coeff 0 ^ n) := by
  have hpd : (C c * q).natDegree ≤ s+t := (natDegree_C_mul_le _ _).trans_eq hqd
  have h := det_toeplitzColumns (n := n) hu hs hv hb hvd hpd
  rw [det_denominatorColumns hu hs hvd, det_numerator_reorder,
    det_orderedNumerator hs.le hvd hq hqd c] at h
  apply (eq_div_iff (mul_ne_zero (resultant_ne_zero_of_inverse hu hs hvd hb) (pow_ne_zero _ hv))).2
  rw [mul_comm _ (u.resultant v s t * v.coeff 0 ^ n), ← h]
  ring

/-- Distinct-root formula with arbitrary inner and outer block sizes.
The normalized cross product is oriented selected minus unselected. -/
private theorem det_rationalToeplitz_eq_subset {s n t : ℕ} {u v q b : K[X]}
    (hu : u.Monic) (hs : u.natDegree = s) (hv : v.coeff 0 ≠ 0)
    (hb : u ∣ b * v - 1) (hvd : v.natDegree ≤ t)
    (hq : q.Monic) (hqd : q.natDegree = s+t) (c : K)
    (z : Fin (s+t) → K) (hz : ∀ i, q.eval (z i) = 0) (hz' : Function.Injective z) :
    (Matrix.of fun i j : Fin n => rationalCoeff u v b (C c * q) ((i : ℤ) - (j : ℤ))).det =
      ((-1 : K) ^ (n*t) * c^n *
        ∑ S ∈ (univ : Finset (Fin (s+t))).powersetCard t,
          ((∏ j ∈ Sᶜ, v.eval (z j)) * ∏ i ∈ S, (X ^ n * u).eval (z i)) /
          (∏ i ∈ S, ∏ j ∈ Sᶜ, (z i - z j))) /
      (u.resultant v s t * v.coeff 0 ^ n) := by
  rw [det_rationalToeplitz_eq_remainders (n := n) hu hs hv hb hvd hq hqd c]
  have h := det_weightedVandermonde_eq (u := v) (v := X^n*u) hq hqd z hz
  have hh : (weightedVandermonde (s := s) (t := t) z (fun i => v.eval (z i))
      (fun i => (X^n*u).eval (z i))).det =
      (vandermonde z).det * (coeffMatrix (fun i : Fin (s+t) => (i : ℕ)) (fun j =>
        boundaryColumns (s := s) (t := t) n u v j %ₘ q)).det := by
    convert h using 2
    · ext i j
      unfold weightedVandermonde
      cases hj : (degreeIndex s t).symm j <;> simp [hj]
    · rfl
  have heq : (coeffMatrix (fun i : Fin (s+t) => (i : ℕ)) (fun j =>
        boundaryColumns (s := s) (t := t) n u v j %ₘ q)).det =
      (vandermonde z).det⁻¹ * (weightedVandermonde (s := s) (t := t) z
        (fun i => v.eval (z i)) (fun i => (X^n*u).eval (z i))).det := by
    rw [hh, ← mul_assoc, inv_mul_cancel₀ (det_vandermonde_ne_zero_iff.mpr hz'), one_mul]
  rw [heq]
  exact congrArg (fun a : K => ((-1 : K) ^ (n*t) * c^n * a) /
    (u.resultant v s t * v.coeff 0 ^ n))
    (weightedVandermonde_quotient_eq_sum (s := s) (k := t) z (fun i => v.eval (z i))
      (fun i => (X^n*u).eval (z i)) hz')

end RationalToeplitz

end

section

open Polynomial Matrix Finset
open scoped Polynomial BigOperators

namespace RationalToeplitz

variable {K : Type*} [Field K]

/-- The resultant of a monic split inner denominator is the product of the
outer denominator evaluated at its roots, counting multiplicities. -/
private theorem resultant_split_inner {r t : ℕ} (δ : Fin r → K) (v : K[X])
    (hv : v.natDegree ≤ t) :
    (∏ i, (X - C (δ i))).resultant v r t = ∏ i, v.eval (δ i) := by
  let u : K[X] := ∏ i, (X - C (δ i))
  have hu : u.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd : u.natDegree = r := by
    simp [u, natDegree_prod' _ _ (by simp : ∏ i : Fin r, (X - C (δ i)).leadingCoeff ≠ 0)]
  change u.resultant v r t = _
  conv_lhs => rw [← hd]
  change (∏ i, (X - C (δ i))).resultant v (∏ i, (X - C (δ i))).natDegree t = _
  rw [resultant_prod_left _ _ _ _ (by simp) hv]
  simp [resultant_X_sub_C_left, hv]

/-- The signed subset formula in balanced split-pole coordinates. Both pole
groups permit repeated roots. The factors of the outer pole radii cancel
between the numerator weights and the resultant. -/
theorem det_balanced_split_poles {r n : ℕ} (δ ρ : Fin r → K)
    (hρ : ∀ i, ρ i ≠ 0)
    {q b : K[X]} (hq : q.Monic) (hqd : q.natDegree = r+r) (c : K)
    (z : Fin (r+r) → K) (hz : ∀ i, q.eval (z i) = 0) (hz' : Function.Injective z)
    (hb : (∏ i, (X - C (δ i))) ∣ b * (∏ i, (1 - C ((ρ i)⁻¹) * X)) - 1) :
    (Matrix.of fun i j : Fin n => rationalCoeff
      (∏ i, (X - C (δ i))) (∏ i, (1 - C ((ρ i)⁻¹) * X)) b (C c*q)
      ((i : ℤ) - (j : ℤ))).det =
      ∑ S ∈ (univ : Finset (Fin (r+r))).powersetCard r,
        (((-1 : K)^r * c * ∏ i ∈ S, z i)^n *
          ((∏ i ∈ S, ∏ α, (z i - δ α)) * ∏ j ∈ Sᶜ, ∏ β, (ρ β - z j))) /
          ((∏ α, ∏ β, (ρ β - δ α)) * ∏ i ∈ S, ∏ j ∈ Sᶜ, (z i - z j)) := by
  classical
  let u : K[X] := ∏ i, (X - C (δ i))
  let v : K[X] := ∏ i, (1 - C ((ρ i)⁻¹) * X)
  let w : K := ∏ i, (ρ i)⁻¹
  have hu : u.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hs : u.natDegree = r := by
    simp [u, natDegree_prod' _ _ (by simp : ∏ i : Fin r, (X - C (δ i)).leadingCoeff ≠ 0)]
  have hv0 : v.coeff 0 = 1 := by
    change v.constantCoeff = 1
    simp [v]
  have hvd : v.natDegree ≤ r := by
    have hd (i : Fin r) : (1 - C ((ρ i)⁻¹) * X : K[X]).natDegree ≤ 1 := by
      apply natDegree_sub_le_of_le (m := 1) (n := 1)
      · simp
      · exact (natDegree_mul_le (p := C ((ρ i)⁻¹)) (q := X)).trans (by simp)
    calc
      v.natDegree ≤ ∑ i : Fin r, (1 - C ((ρ i)⁻¹) * X : K[X]).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ => hd i
      _ = r := by simp
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hρ i)
  have hevalU (x : K) : u.eval x = ∏ i, (x - δ i) := by simp [u, eval_prod]
  have hevalV (x : K) : v.eval x = w * ∏ i, (ρ i - x) := by
    simp only [v, w, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp [hρ i]
  have hres : u.resultant v r r = w^r * ∏ α, ∏ β, (ρ β - δ α) := by
    rw [show u.resultant v r r = ∏ i, v.eval (δ i) from resultant_split_inner δ v hvd]
    simp_rw [hevalV, Finset.prod_mul_distrib]
    simp
  have hres0 : u.resultant v r r ≠ 0 :=
    resultant_ne_zero_of_inverse hu hs hvd hb
  change (Matrix.of fun i j : Fin n => rationalCoeff u v b (C c*q) ((i : ℤ)-(j : ℤ))).det = _
  change u ∣ b * v - 1 at hb
  rw [det_rationalToeplitz_eq_subset (u := u) (v := v) (n := n) hu hs (by rw [hv0]; exact one_ne_zero)
    hb hvd hq hqd c z hz hz', hv0, one_pow, mul_one, hres, Finset.mul_sum]
  -- factor out the common denominator by distributing over the finite sum
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp hS).2
  have hc : Sᶜ.card = r := by simp [Finset.card_compl, hcard]
  simp_rw [hevalV, eval_mul, eval_pow, eval_X, hevalU, Finset.prod_mul_distrib]
  rw [Finset.prod_const, hc, Finset.prod_pow S n z, mul_pow, mul_pow, ← pow_mul]
  have hprod : (∏ α, ∏ β, (ρ β - δ α)) ≠ 0 := by
    intro hzero
    exact hres0 (by rw [hres, hzero, mul_zero])
  have hcross : (∏ i ∈ S, ∏ j ∈ Sᶜ, (z i-z j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun he => (Finset.mem_compl.mp hj) (hz' he ▸ hi)
  field_simp [hw, hprod, hcross]
  ring

end RationalToeplitz

end
