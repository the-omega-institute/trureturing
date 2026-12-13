/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSpectralDecimation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSpectralDecimation
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Spectral Decimation for dyadic signed-path continuants. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerContinuants
import D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

section

open Matrix Polynomial
open scoped BigOperators

namespace BlattnerTrace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The degree of the reciprocal determinant counts the nonzero eigenvalues with
algebraic multiplicity. -/
theorem card_nonzero_roots (E : Matrix ι ι ℂ) :
    (E.charpoly.roots.filter (· ≠ 0)).card = E.charpolyRev.natDegree := by
  classical
  have hc := Multiset.card_eq_countP_add_countP (· ≠ (0 : ℂ)) E.charpoly.roots
  simp only [Multiset.countP_eq_card_filter, not_ne_iff] at hc
  have hz : (E.charpoly.roots.filter (· = 0)).card = E.charpoly.natTrailingDegree := by
    rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
      ← Polynomial.count_roots, Multiset.count_eq_card_filter_eq]
    simp [eq_comm]
  rw [← Matrix.reverse_charpoly, Polynomial.reverse_natDegree]
  rw [(IsAlgClosed.splits E.charpoly).natDegree_eq_card_roots, hc, hz]
  omega

/-- Eliminating the first part of the bipartition gives the smaller determinant
with parameter squared. -/
theorem det_bipartite {R : Type*} [CommRing R]
    (B : Matrix ι κ R) (C : Matrix κ ι R) (z : R) :
    (1 - z • (Matrix.fromBlocks 0 B C 0)).det =
      (1 - z ^ 2 • (C * B)).det := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks 1 0 (z • C) 1
  have hL : L.det = 1 := by simp [L]
  have hM : (1 - z • (Matrix.fromBlocks 0 B C 0) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) =
      Matrix.fromBlocks 1 (-(z • B)) (-(z • C)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, Matrix.fromBlocks]
  have hp : L * Matrix.fromBlocks 1 (-(z • B)) (-(z • C)) 1 =
      Matrix.fromBlocks 1 (-(z • B)) 0 (1 - z ^ 2 • (C * B)) := by
    simp [L, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_two, sub_eq_add_neg, add_comm]
  rw [hM, ← one_mul (Matrix.det _), ← hL, ← Matrix.det_mul, hp,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private theorem comp_matrix {R : Type*} [CommRing R] (q : R[X]) (A : Matrix ι ι R) :
    (Polynomial.compRingHom q).mapMatrix (1 - (X : R[X]) • A.map C) =
      1 - q • A.map C := by
  ext i j : 1
  change Polynomial.compRingHom q ((1 - (X : R[X]) • A.map C) i j) = _
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_sub, map_mul, Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
    Polynomial.C_comp, Matrix.one_apply]
  split <;> simp

theorem charpolyRev_bipartite {R : Type*} [CommRing R]
    (B : Matrix ι κ R) (C' : Matrix κ ι R) :
    (Matrix.fromBlocks 0 B C' 0).charpolyRev =
      (C' * B).charpolyRev.comp (X ^ 2) := by
  change (1 - (X : R[X]) • (Matrix.fromBlocks 0 B C' 0).map C).det = _
  have hmap : (Matrix.fromBlocks 0 B C' 0).map C =
      Matrix.fromBlocks 0 (B.map C) (C'.map C) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]
  rw [hmap, det_bipartite]
  change _ = Polynomial.compRingHom (X ^ 2) (1 - X • (C' * B).map C).det
  rw [RingHom.map_det, comp_matrix, Matrix.map_mul (f := Polynomial.C)]

noncomputable def reciprocalFactors (rs : Multiset ℂ) : ℂ[X] :=
  (rs.map fun z => 1 - C z * X).prod

theorem reverse_root_factors (rs : Multiset ℂ) :
    (rs.map fun z => X - C z).prod.reverse = reciprocalFactors rs := by
  induction rs using Multiset.induction_on with
  | empty => simpa [reciprocalFactors] using (Polynomial.reverse_C (1 : ℂ))
  | cons z rs ih =>
      simp only [reciprocalFactors, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.reverse_mul_of_domain] at ih ⊢
      rw [ih]
      have h : (X - C z).reverse = 1 - C z * X := by
        rw [sub_eq_add_neg, ← map_neg, reverse_add_C]
        simp [sub_eq_add_neg, Polynomial.reverse, Polynomial.reflect]
      rw [h]

private theorem reciprocalFactors_square (rs : Multiset ℂ) :
    reciprocalFactors rs * (reciprocalFactors rs).comp (-X) =
      (reciprocalFactors (rs.map fun z => z ^ 2)).comp (X ^ 2) := by
  induction rs using Multiset.induction_on with
  | empty => simp [reciprocalFactors]
  | cons z rs ih =>
      simp only [reciprocalFactors, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      simp only [mul_comp, sub_comp, one_comp, C_comp, X_comp]
      rw [mul_mul_mul_comm, ih, Polynomial.C_pow]
      congr 1
      ring

private theorem reciprocalFactors_coeff (rs : Multiset ℂ) :
    (reciprocalFactors rs).coeff 0 = 1 ∧
      (reciprocalFactors rs).coeff 1 = -rs.sum := by
  induction rs using Multiset.induction_on with
  | empty => simp [reciprocalFactors, Polynomial.coeff_one]
  | cons z rs ih =>
      simp only [reciprocalFactors, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      constructor
      · simp [Polynomial.mul_coeff_zero, ih.1]
      · rw [sub_mul, Polynomial.coeff_sub, one_mul, mul_assoc, mul_comm X,
          Polynomial.coeff_C_mul, show (1 : ℕ) = 0 + 1 by rfl,
          Polynomial.coeff_mul_X, ih.1, ih.2]
        simp
        ring

set_option maxHeartbeats 800000 in
private theorem charpolyRev_sq_comp (E : Matrix ι ι ℂ) :
    (E ^ 2).charpolyRev.comp (X ^ 2) = E.charpolyRev * E.charpolyRev.comp (-X) := by
  simp only [Matrix.charpolyRev]
  change Polynomial.compRingHom (X ^ 2) (1 - X • (E ^ 2).map C).det =
    (1 - X • E.map C).det * Polynomial.compRingHom (-X) (1 - X • E.map C).det
  rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  rw [comp_matrix, comp_matrix]
  change 1 - (X : ℂ[X]) ^ 2 • Polynomial.C.mapMatrix (E ^ 2) = _
  rw [map_pow, ← smul_pow, neg_smul]
  have h (U : Matrix ι ι ℂ[X]) : 1 - U ^ 2 = (1 - U) * (1 - -U) := by
    noncomm_ring
  exact h _

/-- Sum of squared eigenvalues, counted with algebraic multiplicity. -/
theorem trace_sq_eq_sum_roots (E : Matrix ι ι ℂ) :
    (E ^ 2).trace = (E.charpoly.roots.map fun z => z ^ 2).sum := by
  have hE : E.charpolyRev = reciprocalFactors E.charpoly.roots := by
    rw [← E.reverse_charpoly]
    exact (congrArg Polynomial.reverse
      ((IsAlgClosed.splits _).eq_prod_roots_of_monic E.charpoly_monic)).trans
        (reverse_root_factors _)
  have hpoly := (charpolyRev_sq_comp E).trans (by
    rw [hE, reciprocalFactors_square])
  have hinj : Function.Injective (Polynomial.compRingHom (X ^ 2 : ℂ[X])) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    change p.comp (X ^ 2) = 0 at hp
    by_contra hn
    have he := Polynomial.leadingCoeff_comp (p := p) (q := X ^ 2) (by simp)
    simp [hp] at he
    exact hn (Polynomial.leadingCoeff_eq_zero.mp he.symm)
  have h := hinj hpoly
  have hc := congrArg (fun p : ℂ[X] => p.coeff 1) h
  rw [Matrix.coeff_charpolyRev_eq_neg_trace, (reciprocalFactors_coeff _).2] at hc
  exact neg_injective hc

theorem trace_sq_eq_sum_nonzero_roots (E : Matrix ι ι ℂ) :
    (E ^ 2).trace = ((E.charpoly.roots.filter (· ≠ 0)).map fun z => z ^ 2).sum := by
  rw [trace_sq_eq_sum_roots]
  generalize E.charpoly.roots = rs
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons z rs ih => by_cases hz : z = 0 <;> simp [hz, ih]

private theorem sum_sq_norm_le (rs : Multiset ℂ) (h : ∀ z ∈ rs, ‖z‖ ≤ 4) :
    ‖(rs.map fun z => z ^ 2).sum‖ ≤ 16 * (rs.card : ℝ) := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons a rs ih =>
      have ha := h a (by simp)
      have hrest := ih (fun a ha => h a (by simp [ha]))
      have ha' : ‖a ^ 2‖ ≤ 16 := by
        rw [norm_pow]
        nlinarith [norm_nonneg a]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      linarith [norm_add_le (a ^ 2) (rs.map fun z => z ^ 2).sum]

/-- Arithmetic consequence of the trace identity, with zeros already removed
from the root multiset. -/
theorem defects_le_six_of_root_sum (rs : Multiset ℂ) (N : ℕ) (b : ℤ)
    (hb : -1 ≤ b) (hc : rs.card ≤ 3) (hr : ∀ z ∈ rs, ‖z‖ ≤ 4)
    (htrace : (rs.map fun z => z ^ 2).sum = (8 * (N : ℂ) + 4 * (b : ℂ))) :
    N ≤ 6 := by
  have ht := sum_sq_norm_le rs hr
  rw [htrace] at ht
  have hc' : (rs.card : ℝ) ≤ 3 := by exact_mod_cast hc
  have hb' : (-1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hre := Complex.re_le_norm (8 * (N : ℂ) + 4 * (b : ℂ))
  simp at hre
  by_contra! hn
  have hn' : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 7 ≤ N by omega)
  linarith

/-- The degree and spectral hypotheses imply the defect bound for the same matrix. -/
theorem defects_le_six (E : Matrix ι ι ℂ) (N : ℕ) (b : ℤ)
    (hb : -1 ≤ b) (hd : E.charpolyRev.natDegree ≤ 3)
    (hr : ∀ z ∈ E.charpoly.roots, z ≠ 0 → ‖z‖ ≤ 4)
    (ht : (E ^ 2).trace = 8 * (N : ℂ) + 4 * (b : ℂ)) :
    N ≤ 6 := by
  apply defects_le_six_of_root_sum (E.charpoly.roots.filter (· ≠ 0)) N b hb
  · exact (card_nonzero_roots E).trans_le hd
  · intro z hz
    exact hr z (Multiset.mem_filter.mp hz).1 (Multiset.mem_filter.mp hz).2
  · exact (trace_sq_eq_sum_nonzero_roots E).symm.trans ht

end BlattnerTrace

end

section

open Matrix Polynomial
open D5.S3.Quantum.FockSpace.ForbiddenNeighbourDeterminant

namespace BlattnerDecimation

noncomputable section

variable {R : Type*} [CommRing R]

/-- The path matrix with unit diagonal removed. -/
def adjacency (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  pathMatrix n a a - 1

theorem adjacency_apply (a : ℕ → R) {n : ℕ} (i j : Fin n) :
    adjacency a n i j =
      if i.val + 1 = j.val then a i.val else if j.val + 1 = i.val then a j.val else 0 := by
  by_cases h : i = j
  · subst j
    simp [adjacency, pathMatrix]
  · simp [adjacency, pathMatrix, h]

/-- Number the original path from zero. The left branch enumerates positions
0,2,…,2h, and the right branch enumerates positions 1,3,…,2h−1. -/
def parity (h : ℕ) : Fin (h + 1) ⊕ Fin h ≃ Fin (2 * h + 1) where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k := if p : k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩
    else .inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp only [dite_eq_left (show (2 * i.val) % 2 = 0 by omega), Sum.inl.injEq]
      apply Fin.ext
      dsimp
      omega
    · simp only [dite_eq_right (show (2 * j.val + 1) % 2 ≠ 0 by omega), Sum.inr.injEq]
      apply Fin.ext
      dsimp
      omega
  right_inv k := by
    apply Fin.ext
    by_cases p : k.val % 2 = 0
    · dsimp
      rw [dite_eq_left p]
      dsimp
      omega
    · dsimp
      rw [dite_eq_right p]
      dsimp
      omega

def incidence (a : ℕ → R) (h : ℕ) : Matrix (Fin (h + 1)) (Fin h) R :=
  fun i j => if i.val = j.val then a (2 * j.val)
    else if i.val = j.val + 1 then a (2 * j.val + 1) else 0

def decimated (a : ℕ → R) (h : ℕ) : Matrix (Fin h) (Fin h) R :=
  (incidence a h)ᵀ * incidence a h

theorem adjacency_reindex (a : ℕ → R) (h : ℕ) :
    (adjacency a (2*h+1)).submatrix (parity h) (parity h) =
      fromBlocks 0 (incidence a h) (incidence a h)ᵀ 0 := by
  ext i j
  simp only [Matrix.submatrix_apply, adjacency_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [parity, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, incidence]
  · simp [show 2*i.val+1 ≠ 2*j.val by omega, show 2*j.val+1 ≠ 2*i.val by omega]
  · by_cases h₀ : i.val = j.val
    · simp [h₀]
    · simp [h₀, show 2*j.val+1+1 = 2*i.val ↔ i.val = j.val+1 by omega]
  · by_cases h₀ : j.val = i.val
    · simp [h₀, show 2*i.val+1+1 ≠ 2*i.val by omega]
    · simp [h₀, show 2*i.val+1+1 = 2*j.val ↔ j.val = i.val+1 by omega]
  · simp [show 2*i.val+1 ≠ 2*j.val by omega, show 2*j.val+1 ≠ 2*i.val by omega]

private theorem original_det (a s : ℕ → R) (hs : ∀ i, a i ^ 2 = -s i)
    (b n : ℕ) :
    (pathMatrix n (fun i => -(X * C (a (b+i)))) (fun i => -(X * C (a (b+i))))).det =
      (BlattnerContinuants.signed s b n).comp (X ^ 2) := by
  induction n using Nat.twoStepInduction generalizing b with
  | zero => simp [BlattnerContinuants.signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one =>
      simp [pathMatrix]
  | more n ih ih' =>
      rw [path_det_recurrence]
      have shift (k : ℕ) : (fun i => -(X * C (a (b + (i + k))))) =
          (fun i => -(X * C (a ((b+k)+i)))) := by
        funext i
        rw [show b + (i+k) = (b+k)+i by omega]
      rw [shift 1, shift 2]
      rw [ih', ih]
      simp only [BlattnerContinuants.signed_eq_interval, BlattnerContinuants.interval_left,
        one_mul, add_comp, mul_comp, C_comp, X_comp, Nat.add_zero]
      rw [show -(X * C (a b)) * -(X * C (a b)) = -(C (s b) * X ^ 2) by
        calc
          _ = X ^ 2 * C (a b ^ 2) := by rw [Polynomial.C_pow]; ring
          _ = _ := by rw [hs, map_neg]; ring]
      ring

theorem adjacency_charpolyRev (a : ℕ → R) (h : ℕ) :
    (adjacency a (2*h+1)).charpolyRev =
      (decimated a h).charpolyRev.comp (X ^ 2) := by
  have hr : (adjacency a (2*h+1)).charpolyRev =
      ((adjacency a (2*h+1)).submatrix (parity h) (parity h)).charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly]
    congr 1
    simpa [Matrix.reindex_apply] using
      (Matrix.charpoly_reindex (parity h).symm (adjacency a (2*h+1))).symm
  rw [hr, adjacency_reindex, BlattnerTrace.charpolyRev_bipartite, decimated]

set_option maxHeartbeats 800000 in
/-- The signed matching polynomial equals the reciprocal determinant on every
other vertex. The edge squares are the negatives of the original signs. -/
theorem signed_eq_charpolyRev (a s : ℕ → ℂ) (hs : ∀ i, a i ^ 2 = -s i) (h : ℕ) :
    BlattnerContinuants.signed s 0 (2*h+1) = (decimated a h).charpolyRev := by
  have hpath : 1 - (X : ℂ[X]) • (adjacency a (2*h+1)).map C =
      pathMatrix (2*h+1) (fun i => -(X * C (a i))) (fun i => -(X * C (a i))) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [adjacency_apply, pathMatrix]
    · by_cases h₁ : i.val + 1 = j.val <;> by_cases h₂ : j.val + 1 = i.val <;>
        simp [adjacency_apply, pathMatrix, hij, h₁, h₂]
  have horig : (adjacency a (2*h+1)).charpolyRev =
      (BlattnerContinuants.signed s 0 (2*h+1)).comp (X ^ 2) := by
    rw [Matrix.charpolyRev, hpath]
    simpa using original_det a s hs 0 (2*h+1)
  apply (injective_iff_map_eq_zero (Polynomial.compRingHom (X ^ 2 : ℂ[X]))).mpr
  · intro p hp
    change p.comp (X ^ 2) = 0 at hp
    have he := Polynomial.leadingCoeff_comp (p := p) (q := X ^ 2) (by simp)
    simp [hp] at he
    exact Polynomial.leadingCoeff_eq_zero.mp he.symm
  · exact horig.symm.trans (adjacency_charpolyRev a h)

private theorem incidence_apply {h : ℕ} (a : ℕ → R) (k : Fin (h+1)) (i : Fin h) :
    incidence a h k i =
      (if k = i.castSucc then a (2*i.val) else 0) +
        (if k = i.succ then a (2*i.val+1) else 0) := by
  unfold incidence
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split <;> split <;> simp_all

theorem decimated_apply {h : ℕ} (a : ℕ → R) (i j : Fin h) :
    decimated a h i j =
      if i = j then a (2*i.val)^2 + a (2*i.val+1)^2
      else if i.val+1 = j.val then a (2*i.val+1) * a (2*j.val)
      else if j.val+1 = i.val then a (2*i.val) * a (2*j.val+1) else 0 := by
  simp only [decimated, Matrix.mul_apply, Matrix.transpose_apply, incidence_apply,
    add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split <;> split <;> split <;> simp_all [pow_two] <;> omega

theorem decimated_diagonal {h : ℕ} (a s : ℕ → R) (hs : ∀ i, a i ^ 2 = -s i)
    (i : Fin h) :
    decimated a h i i = -s (2*i.val) - s (2*i.val+1) := by
  simp [decimated_apply, hs, sub_eq_add_neg]

theorem decimated_adjacent_product {h : ℕ} (a s : ℕ → R) (hs : ∀ i, a i ^ 2 = -s i)
    (i j : Fin h) (hij : i.val + 1 = j.val) :
    decimated a h i j * decimated a h j i = s (2*i.val+1) * s (2*j.val) := by
  have hn : i ≠ j := by
    intro he
    subst j
    omega
  rw [decimated_apply, decimated_apply]
  simp only [ite_eq_right hn, ite_eq_right (Ne.symm hn), ite_eq_left hij,
    ite_eq_right (show j.val+1 ≠ i.val by omega)]
  calc
    _ = a (2*i.val+1)^2 * a (2*j.val)^2 := by ring
    _ = _ := by rw [hs, hs, neg_mul_neg]

end
end BlattnerDecimation

end

section

open Matrix Polynomial
open BlattnerDecimation
open scoped BigOperators

namespace BlattnerBounds

private theorem sum_right {R : Type*} [AddCommMonoid R] {n : ℕ}
    (i : Fin n) (f : Fin n → R) :
    (∑ j, if i.val + 1 = j.val then f j else 0) =
      if h : i.val + 1 < n then f ⟨i.val+1,h⟩ else 0 := by
  split
  · rename_i h
    simp only [← Fin.ext_iff (a := (⟨i.val+1,h⟩ : Fin n)), Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

/-- Same neighbor sum with the left neighbor, absent at vertex zero. -/
private theorem sum_left {R : Type*} [AddCommMonoid R] {n : ℕ}
    (i : Fin n) (f : Fin n → R) :
    (∑ j, if j.val + 1 = i.val then f j else 0) =
      if h : 0 < i.val then f ⟨i.val-1,by omega⟩ else 0 := by
  split
  · rename_i h
    have he (j : Fin n) : j.val+1 = i.val ↔ j = ⟨i.val-1,by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rename_i h
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

private noncomputable def weight (n i : ℕ) : ℝ := ((i : ℝ) + 1) * ((n : ℝ) - i)

private theorem weight_pos {n : ℕ} (i : Fin n) : 0 < weight n i.val := by
  unfold weight
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  positivity

private theorem weighted_row_lt {n : ℕ} (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ = 1) (i : Fin n) :
    (∑ j, ‖adjacency a n i j‖ * weight n j.val) < 2 * weight n i.val := by
  have he (j : Fin n) : ‖adjacency a n i j‖ * weight n j.val =
      (if i.val+1 = j.val then weight n j.val else 0) +
      (if j.val+1 = i.val then weight n j.val else 0) := by
    rw [adjacency_apply]
    by_cases hr : i.val+1 = j.val <;> by_cases hl : j.val+1 = i.val <;>
      first | omega | simp [hr, hl, ha]
  simp_rw [he, Finset.sum_add_distrib, sum_right, sum_left]
  split <;> split
  · rename_i hr hl
    have hl' : ((i.val-1 : ℕ) : ℝ) = (i.val : ℝ)-1 := by
      exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ i.val by omega))
    simp only [weight, Nat.cast_add, Nat.cast_one, hl']
    nlinarith
  · rename_i hr hl
    have hi : i.val = 0 := by omega
    simp [weight, hi]
    linarith
  · rename_i hr hl
    have hi : n = i.val + 1 := by omega
    have hi' : (n : ℝ) = (i.val : ℝ)+1 := by exact_mod_cast hi
    have hl' : ((i.val-1 : ℕ) : ℝ) = (i.val : ℝ)-1 := by
      exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ i.val by omega))
    simp only [weight, hi', hl']
    nlinarith
  · have hi : i.val = 0 := by omega
    have hn : n = 1 := by omega
    norm_num [weight, hi, hn]

private theorem mulVec_of_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {z : ℂ} (hz : A.charpoly.IsRoot z) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hz' : (Matrix.scalar ι z - A).det = 0 := by
    simpa only [Polynomial.IsRoot, Matrix.eval_charpoly] using hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at he
  rw [← he, Matrix.scalar_apply]
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem adjacency_root_norm_lt_two {n : ℕ} (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ = 1)
    (z : ℂ) (hz : (adjacency a n).charpoly.IsRoot z) : ‖z‖ < 2 := by
  obtain ⟨v, hv, he⟩ := mulVec_of_root _ hz
  have hv' : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  obtain ⟨j, hj⟩ := hv'
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖v k‖ / weight n k.val) ⟨j, Finset.mem_univ _⟩
  let c := ‖v i‖ / weight n i.val
  have hc : 0 < c :=
    (div_pos (norm_pos_iff.mpr hj) (weight_pos j)).trans_le (hi j (Finset.mem_univ _))
  have hi' : ‖v i‖ = c * weight n i.val := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (weight_pos i).ne']
  have hb (k : Fin n) : ‖v k‖ ≤ c * weight n k.val :=
    (div_le_iff₀ (weight_pos k)).mp (hi k (Finset.mem_univ _))
  have ht : ‖z‖ * (c * weight n i.val) < 2 * (c * weight n i.val) := calc
    _ = ‖(adjacency a n *ᵥ v) i‖ := by
      rw [he, Pi.smul_apply, smul_eq_mul, norm_mul, hi']
    _ ≤ ∑ k, ‖adjacency a n i k‖ * ‖v k‖ := by
      simpa only [Matrix.mulVec, dotProduct, norm_mul] using
        (norm_sum_le Finset.univ fun k => adjacency a n i k * v k)
    _ ≤ ∑ k, ‖adjacency a n i k‖ * (c * weight n k.val) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
    _ = c * ∑ k, ‖adjacency a n i k‖ * weight n k.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ < _ := by nlinarith [mul_lt_mul_of_pos_left (weighted_row_lt a ha i) hc]
  by_contra! hn
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn (mul_pos hc (weight_pos i)).le)) ht

private theorem reverse_eval_inv_eq_zero (p : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    p.reverse.eval z⁻¹ = 0 ↔ p.eval z = 0 := by
  let := invertibleOfNonzero hz
  simpa [invOf_eq_inv] using (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z p)

theorem decimated_root_norm_lt_four (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ = 1)
    (h : ℕ) (μ : ℂ) (hμ : (decimated a h).charpoly.IsRoot μ) : ‖μ‖ < 4 := by
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq μ (n := 2) (by decide)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp_all
  have hm0 : (decimated a h).charpolyRev.eval μ⁻¹ = 0 := by
    rw [← Matrix.reverse_charpoly]
    exact (reverse_eval_inv_eq_zero _ hμ0).mpr hμ
  have ha0 : (adjacency a (2*h+1)).charpolyRev.eval z⁻¹ = 0 := by
    rw [adjacency_charpolyRev, Polynomial.eval_comp]
    have hzinv : z⁻¹ ^ 2 = μ⁻¹ := by rw [← hz, inv_pow]
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, hzinv] using hm0
  rw [← Matrix.reverse_charpoly] at ha0
  have hzn := adjacency_root_norm_lt_two a ha z ((reverse_eval_inv_eq_zero _ hz0).mp ha0)
  rw [← hz, norm_pow]
  nlinarith [norm_nonneg z]

/-- Diagonal entry on the retained vertices, in zero-based indexing. -/
def diagonalWeight {R : Type*} [Ring R] (s : ℕ → R) (i : ℕ) : R :=
  -s (2*i) - s (2*i+1)

/-- Product of the two entries across the retained edge starting at vertex i. -/
def edgeProduct {R : Type*} [Mul R] (s : ℕ → R) (i : ℕ) : R :=
  s (2*i+1) * s (2*(i+1))

theorem trace_sq_path {R : Type*} [CommRing R] (a s : ℕ → R)
    (hs : ∀ i, a i ^ 2 = -s i) (n : ℕ) :
    (decimated a (n+1) ^ 2).trace =
      (∑ i : Fin (n+1), diagonalWeight s i.val ^ 2) +
        2 * ∑ i : Fin n, edgeProduct s i.val := by
  have hterm (i j : Fin (n+1)) :
      decimated a (n+1) i j * decimated a (n+1) j i =
        (if i = j then diagonalWeight s i.val ^ 2 else 0) +
        (if i.val+1 = j.val then edgeProduct s i.val else 0) +
        (if j.val+1 = i.val then edgeProduct s j.val else 0) := by
    by_cases hij : i = j
    · subst j
      simp [decimated_diagonal a s hs, diagonalWeight, pow_two]
    · by_cases hr : i.val+1 = j.val
      · simp [hij, hr, show j.val+1 ≠ i.val by omega,
          decimated_adjacent_product a s hs i j hr, edgeProduct]
      · by_cases hl : j.val+1 = i.val
        · rw [mul_comm, decimated_adjacent_product a s hs j i hl]
          simp [hij, hr, hl, edgeProduct]
        · simp [decimated_apply, hij, hr, hl]
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hterm,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_right, sum_left]
  have hr :
      (∑ i : Fin (n+1), if h : i.val+1 < n+1 then edgeProduct s i.val else 0) =
        ∑ i : Fin n, edgeProduct s i.val := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hl :
      (∑ i : Fin (n+1), if h : 0 < i.val then edgeProduct s (i.val-1) else 0) =
        ∑ i : Fin n, edgeProduct s i.val := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hr, hl]
  ring

end BlattnerBounds

end
