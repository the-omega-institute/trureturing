/- GID: D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic]
   utility: none
   digest: Positive label counts give monic real-rooted all-map matching polynomials. -/

import D5.S3.Combinatorics.Graph.Polynomials.GroupedDeterminant
import Mathlib.Combinatorics.SimpleGraph.Basic

open scoped BigOperators Polynomial
open Polynomial D5.S3.Combinatorics.Graph.Polynomials.GroupedDeterminant

namespace D5.S3.Combinatorics.Graph.Polynomials.AllMapMatchingPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The skew sign entry on an edge, with a zero contribution from a tie. -/
def signEntry (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (a b : V × Fin m) : ℂ :=
  if G.Adj a.1 b.1 then
    if a.2 < b.2 then 1 else if b.2 < a.2 then -1 else 0
  else 0

/-- The Hermitian matrix on the enlarged set of all labeled vertices. -/
private def signBlock (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    Matrix (V × Fin m) (V × Fin m) ℂ :=
  Matrix.of fun a b => Complex.I * signEntry G a b

omit [Fintype V] [DecidableEq V] in
private theorem signBlock_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (signBlock G m).IsHermitian := by
  ext a b
  change star (Complex.I * signEntry G b a) = Complex.I * signEntry G a b
  by_cases hadj : G.Adj a.1 b.1
  · have hadj' := hadj.symm
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · simp [signEntry, hadj, hadj', h, h.not_gt]
    · simp [signEntry, h]
    · simp [signEntry, hadj, hadj', h, h.not_gt]
  · have hadj' : ¬G.Adj b.1 a.1 := fun h => hadj h.symm
    simp [signEntry, hadj, hadj']

/-- The skew-adjacency sign matrix for a map, extended by zero across ties. -/
def mapSign (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (f : V → Fin m) :
    Matrix V V ℂ :=
  Matrix.of fun u v => signEntry G (u, f u) (v, f v)

omit [Fintype V] [DecidableEq V] in


/-- The normalized average of `det (x I + i B_f)` over all maps to `Fin m`. -/
noncomputable def allMapEval (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (x : ℂ) : ℂ :=
  ((m : ℂ) ^ Fintype.card V)⁻¹ *
    ∑ f : V → Fin m, (Matrix.scalar V x + Complex.I • mapSign G f).det

/-- Polynomial whose evaluation is the exact all-map average. -/
noncomputable def allMapPoly (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : ℂ[X] :=
  C (((m : ℂ) ^ Fintype.card V)⁻¹) *
    ∑ f : V → Fin m, (-(Complex.I • mapSign G f)).charpoly

private theorem eval_neg_charpoly (A : Matrix V V ℂ) (x : ℂ) :
    ((-A).charpoly).eval x = (Matrix.scalar V x + A).det := by
  rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.charmatrix, Matrix.scalar_apply, h, sub_neg_eq_add]

theorem allMapPoly_eval (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (x : ℂ) :
    (allMapPoly G m).eval x = allMapEval G m x := by
  simp only [allMapPoly, allMapEval, eval_mul, eval_C, eval_finsetSum, eval_neg_charpoly]

theorem allMapPoly_monic_natDegree (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm : 0 < m) :
    (allMapPoly G m).Monic ∧ (allMapPoly G m).natDegree = Fintype.card V := by
  have hne : (m : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  have hle : (allMapPoly G m).natDegree ≤ Fintype.card V := by
    unfold allMapPoly
    refine (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_sum_le_of_forall_le _ _ fun f _ => by rw [Matrix.charpoly_natDegree_eq_dim]
  have hc : (allMapPoly G m).coeff (Fintype.card V) = 1 := by
    rw [allMapPoly, coeff_C_mul, finsetSum_coeff]
    have ht (f : V → Fin m) : (-(Complex.I • mapSign G f)).charpoly.coeff (Fintype.card V) = 1 := by
      rw [← Matrix.charpoly_natDegree_eq_dim (-(Complex.I • mapSign G f)), coeff_natDegree]
      exact (Matrix.charpoly_monic _).leadingCoeff
    simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact inv_mul_cancel₀ hne
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hc,
    le_antisymm hle (le_natDegree_of_ne_zero (hc.trans_ne one_ne_zero))⟩

private def labelEmbedding {m : ℕ} (f : V → Fin m) : V ↪ V × Fin m :=
  ⟨fun v => (v, f v), fun _ _ h => congrArg Prod.fst h⟩

private def labelGraph {m : ℕ} (f : V → Fin m) : Finset (V × Fin m) :=
  Finset.univ.map (labelEmbedding f)

omit [DecidableEq V] in
private theorem mem_labelGraph {m : ℕ} {f : V → Fin m} {a : V × Fin m} :
    a ∈ labelGraph f ↔ a.2 = f a.1 := by
  rcases a with ⟨u, i⟩
  rw [labelGraph, Finset.mem_map]
  constructor
  · rintro ⟨w, _, hw⟩
    change (w, f w) = (u, i) at hw
    cases hw
    rfl
  · intro hi
    exact ⟨u, Finset.mem_univ _, Prod.ext rfl hi.symm⟩

private theorem blockSize_univ {m : ℕ} (v : V) :
    blockSize Prod.fst (Finset.univ : Finset (V × Fin m)) v = m := by
  let e : Fin m ↪ V × Fin m := ⟨fun i => (v, i), fun _ _ h => congrArg Prod.snd h⟩
  have he : (Finset.univ.filter (fun a : V × Fin m => a.1 = v)) = Finset.univ.map e := by
    ext ⟨u, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change u = v ↔ ∃ j : Fin m, (v, j) = (u, i)
    exact ⟨fun h => ⟨i, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
  simp [blockSize, he]

private theorem blockSize_labelGraph {m : ℕ} (f : V → Fin m) (v : V) :
    blockSize Prod.fst (labelGraph f) v = 1 := by
  have h : ((labelGraph f).filter fun a => a.1 = v) = {(v, f v)} := by
    ext ⟨u, i⟩
    simp only [Finset.mem_filter, mem_labelGraph, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨rfl, hi⟩
    · rintro ⟨rfl, hi⟩
      exact ⟨hi, rfl⟩
  simp [blockSize, h]

private theorem exists_labelGraph {m : ℕ} (s : Finset (V × Fin m))
    (hs : ∀ v : V, blockSize Prod.fst s v = 1) : ∃ f, labelGraph f = s := by
  classical
  have hex (v : V) : ∃ i : Fin m, s.filter (fun a => a.1 = v) = {(v, i)} := by
    obtain ⟨⟨u, i⟩, hi⟩ := Finset.card_eq_one.mp (hs v)
    have hm : (u, i) ∈ s.filter (fun a => a.1 = v) := by rw [hi]; simp
    have hu : u = v := (Finset.mem_filter.mp hm).2
    subst u
    exact ⟨i, hi⟩
  choose f hf using hex
  refine ⟨f, ?_⟩
  ext ⟨v, i⟩
  rw [mem_labelGraph]
  have he : (v, i) ∈ s.filter (fun a => a.1 = v) ↔ (v, i) ∈ s := by simp
  rw [hf v] at he
  simpa using he

/-- A principal minor with one survivor in each block is a determinant indexed by vertices. -/
private theorem sum_one_survivor_eq_sum_maps {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (V × Fin m) (V × Fin m) R) :
    (∑ s : Finset (V × Fin m) with (∀ v : V, blockSize Prod.fst s v = 1), principalDet A s) =
    ∑ f : V → Fin m, (A.submatrix (labelEmbedding f) (labelEmbedding f)).det := by
  classical
  symm
  apply Finset.sum_bij (fun f _ => labelGraph f)
  · intro f _
    simp [blockSize_labelGraph]
  · intro f _ g _ h
    funext v
    have hv : (v, f v) ∈ labelGraph f := mem_labelGraph.mpr rfl
    rw [h] at hv
    exact mem_labelGraph.mp hv
  · intro s hs
    obtain ⟨f, hf⟩ := exists_labelGraph s (Finset.mem_filter.mp hs).2
    exact ⟨f, Finset.mem_univ _, hf⟩
  · intro f _
    let e : V ≃ labelGraph f := (Equiv.subtypeUnivEquiv (fun v : V => Finset.mem_univ v)).symm.trans
      ((Finset.univ : Finset V).equivMap (labelEmbedding f))
    unfold principalDet
    rw [← Matrix.det_submatrix_equiv_self e
      (A.submatrix (Subtype.val : labelGraph f → V × Fin m) Subtype.val)]
    rfl

/-- The coefficient with exponent `m-1` in each block is the sum over maps of the
corresponding principal determinants. -/
private theorem grouped_one_survivor_coeff {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (A : Matrix (V × Fin m) (V × Fin m) R) :
    ((A.map MvPolynomial.C +
        Matrix.diagonal (fun a : V × Fin m => MvPolynomial.X a.1)).det).coeff
      (blockExponent (fun _ : V => m - 1)) =
    ∑ f : V → Fin m, (A.submatrix (labelEmbedding f) (labelEmbedding f)).det := by
  rw [grouped_diag_coeff, ← sum_one_survivor_eq_sum_maps]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro v
  rw [Finset.compl_eq_univ_sdiff, blockSize_sdiff Prod.fst (Finset.subset_univ _), blockSize_univ]
  have hh : blockSize Prod.fst s v ≤ blockSize Prod.fst Finset.univ v :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
  rw [blockSize_univ] at hh
  omega


omit [Fintype V] [DecidableEq V] in
private theorem signBlock_submatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (f : V → Fin m) :
    (signBlock G m).submatrix (labelEmbedding f) (labelEmbedding f) =
      Complex.I • mapSign G f := rfl

private theorem shifted_signBlock_submatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (f : V → Fin m) (x : ℂ) :
    (signBlock G m + Matrix.diagonal (fun _ => x)).submatrix
        (labelEmbedding f) (labelEmbedding f) =
      Matrix.scalar V x + Complex.I • mapSign G f := by
  ext u v
  simp [Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, signBlock,
    mapSign, labelEmbedding, add_comm]
  rfl

/-- The extracted determinant coefficient is the unnormalized all-map sum. -/
private theorem grouped_sign_coeff (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) (x : ℂ) :
    (((signBlock G m + Matrix.diagonal (fun _ => x)).map MvPolynomial.C +
        Matrix.diagonal (fun a : V × Fin m => MvPolynomial.X a.1)).det).coeff
      (blockExponent (fun _ : V => m - 1)) =
    ∑ f : V → Fin m, (Matrix.scalar V x + Complex.I • mapSign G f).det := by
  rw [grouped_one_survivor_coeff hm]
  exact Finset.sum_congr rfl fun f _ => congrArg Matrix.det (shifted_signBlock_submatrix G f x)

/-- The all-map average is the extracted coefficient divided by the number of maps. -/
private theorem allMapEval_eq_grouped_coeff (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) (x : ℂ) :
    allMapEval G m x =
      ((m : ℂ) ^ Fintype.card V)⁻¹ *
        (((signBlock G m + Matrix.diagonal (fun _ => x)).map MvPolynomial.C +
          Matrix.diagonal (fun a : V × Fin m => MvPolynomial.X a.1)).det).coeff
        (blockExponent (fun _ : V => m - 1)) := by
  rw [grouped_sign_coeff G hm x]
  rfl

/-- The extracted coefficient is nonzero in the upper half-plane for every Hermitian block
matrix with equal positive block sizes. -/
private theorem grouped_coeff_ne_zero_of_im_pos {m : ℕ} (hm : 0 < m)
    (H : Matrix (V × Fin m) (V × Fin m) ℂ) (hH : H.IsHermitian)
    {x : ℂ} (hx : 0 < x.im) :
    (((H + Matrix.diagonal (fun _ => x)).map MvPolynomial.C +
      Matrix.diagonal (fun a : V × Fin m => MvPolynomial.X a.1)).det).coeff
      (blockExponent (fun _ : V => m - 1)) ≠ 0 := by
  let A := H + Matrix.diagonal (fun _ => x)
  have hs : blockSlice A Prod.fst Finset.univ Finset.univ (fun _ : V => 1) (fun _ => 0) ≠ 0 :=
    blockSlice_ne_zero H hH Prod.fst hx _ _ _ _
      (fun v _ => by rw [blockSize_univ]; exact hm) (fun v hv => (hv (Finset.mem_univ v)).elim)
  rw [grouped_one_survivor_coeff hm]
  simp only [blockSlice, Finset.powerset_univ, Finset.mem_univ, true_implies,
    Finset.compl_univ, Finset.prod_empty, mul_one] at hs
  rw [sum_one_survivor_eq_sum_maps] at hs
  exact hs

/-- The all-map average has no zeros in the open upper half-plane. -/
private theorem allMapEval_ne_zero_of_im_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) {x : ℂ} (hx : 0 < x.im) : allMapEval G m x ≠ 0 := by
  rw [allMapEval_eq_grouped_coeff G hm x]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hm.ne')))
    (grouped_coeff_ne_zero_of_im_pos hm _ (signBlock_isHermitian G m) hx)

/-- The complex polynomial is fixed by coefficient conjugation. -/
private theorem allMapPoly_map_conj (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (allMapPoly G m).map (starRingEnd ℂ) = allMapPoly G m := by
  have hchar (f : V → Fin m) :
      let H := -(Complex.I • mapSign G f)
      H.charpoly.map (starRingEnd ℂ) = H.charpoly := by
    intro H
    have hH : H.IsHermitian := by
      dsimp [H]
      rw [← signBlock_submatrix G f]
      exact ((signBlock_isHermitian G m).submatrix (labelEmbedding f)).neg
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_transpose (H.map (starRingEnd ℂ))]
    change H.conjTranspose.charpoly = H.charpoly
    rw [hH.eq]
  simp only [allMapPoly, Polynomial.map_mul, map_C, map_inv₀, map_pow, map_natCast]
  congr 1
  change (Polynomial.mapRingHom (starRingEnd ℂ)) (∑ f : V → Fin m,
    (-(Complex.I • mapSign G f)).charpoly) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun f _ => hchar f



theorem allMapPoly_real_rooted (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 0 < m) (x : ℂ) (hroot : (allMapPoly G m).eval x = 0) : x.im = 0 := by
  have hupper : ∀ z : ℂ, 0 < z.im → (allMapPoly G m).eval z ≠ 0 := fun z hz => by
    rw [allMapPoly_eval]
    exact allMapEval_ne_zero_of_im_pos G hm hz
  have hnpos : ¬ 0 < x.im := fun h => hupper x h hroot
  have hconj : (allMapPoly G m).eval (starRingEnd ℂ x) = 0 := by
    rw [← allMapPoly_map_conj G m, eval_map_apply, hroot, map_zero]
  have hnneg : ¬ x.im < 0 := fun h => hupper (starRingEnd ℂ x) (by simpa using neg_pos.mpr h) hconj
  exact le_antisymm (le_of_not_gt hnpos) (le_of_not_gt hnneg)

end D5.S3.Combinatorics.Graph.Polynomials.AllMapMatchingPolynomial
