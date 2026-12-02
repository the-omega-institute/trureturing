/- GID: D5/S3/Combinatorics/SpectralGraph/TwinGraphQuotient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/TwinGraphQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The pair-constant Laplacian quotient, its rank-one form, and the modulo-four separation. -/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
public import D5.S3.Combinatorics.SpectralGraph.TwinGraphModel
public import D5.S3.Combinatorics.SpectralGraph.RootedRankOneSpectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The pair-constant Laplacian quotient

For Aguilar's doubled graph with an apex, use the common coordinate on each
pair and the original apex coordinate. The two off-diagonal apex couplings
are then -1 (root row) and -2 (apex row). The optional edges inside the pairs
make no contribution on this subspace.
-/

@[expose] public section

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

open Matrix SimpleGraph
open scoped BigOperators

variable {V R : Type*}
section Obstruction

open Finset


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix tI - 2M, over a commutative ring. -/
private def pencil {R : Type*} [CommRing R] (M : Matrix ι ι R) (t : R) : Matrix ι ι R :=
  Matrix.of fun i j => (if i = j then t else 0) - 2 * M i j

private theorem det_pencil_zmod (M : Matrix ι ι (ZMod 4)) (t : ZMod 4) :
    (pencil M t).det = ∏ i, (t - 2 * M i i) := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
    change σ i ≠ i at hi
    have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
    have hmem : σ i ∈ (univ : Finset ι).erase i := by simp [hi]
    have hprod : (∏ j : ι, pencil M t (σ j) j) = 0 := by
      rw [← Finset.mul_prod_erase univ (fun j => pencil M t (σ j) j) (mem_univ i)]
      rw [← Finset.mul_prod_erase _ (fun j => pencil M t (σ j) j) hmem]
      simp only [pencil, of_apply, ite_eq_right hi, ite_eq_right hj, zero_sub]
      rw [← mul_assoc]
      have hz : ∀ a b : ZMod 4, -(2 * a) * -(2 * b) = 0 := by decide
      rw [hz, zero_mul]
    rw [hprod, mul_zero]
  · simp
  · simp [pencil]

private theorem cast_det_pencil (M : Matrix ι ι ℤ) (t : ℤ) :
    ((pencil M t).det : ZMod 4) = ∏ i, ((t : ZMod 4) - 2 * (M i i : ZMod 4)) := by
  let f : ℤ →+* ZMod 4 := Int.castRingHom _
  change f (pencil M t).det = _
  rw [RingHom.map_det]
  have hmap : f.mapMatrix (pencil M t) = pencil (f.mapMatrix M) (f t) := by
    ext i j
    by_cases h : i = j <;> simp [pencil, h, f]
  rw [hmap, det_pencil_zmod]
  rfl

/-- The evaluation of (t-2)D(t)-tC(t) is 2 modulo 4 at t=2M_rr+1,
where D and C are the characteristic determinants of 2M and its
r-principal submatrix. -/
private theorem odd_pair_obstruction (M : Matrix ι ι ℤ) (r : ι) :
    let t : ℤ := 2 * M r r + 1
    let D := (pencil M t).det
    let C := ((pencil M t).submatrix
        (Subtype.val : {i : ι // i ≠ r} → ι) Subtype.val).det
    ((t - 2) * D - t * C) % 4 = 2 := by
  classical
  dsimp only
  let t : ℤ := 2 * M r r + 1
  let B : Matrix {i : ι // i ≠ r} {i : ι // i ≠ r} ℤ :=
    M.submatrix Subtype.val Subtype.val
  have hsub : (pencil M t).submatrix
        (Subtype.val : {i : ι // i ≠ r} → ι) Subtype.val = pencil B t := by
    ext i j
    simp [pencil, B, Subtype.ext_iff]
  change ((t - 2) * (pencil M t).det -
    t * ((pencil M t).submatrix (Subtype.val : {i : ι // i ≠ r} → ι) Subtype.val).det) % 4 = 2
  rw [hsub]
  apply (ZMod.intCast_eq_intCast_iff' _ (2 : ℤ) 4).mp
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [cast_det_pencil, cast_det_pencil]
  let g : ι → ZMod 4 := fun i => (t : ZMod 4) - 2 * (M i i : ZMod 4)
  have hprod : (∏ i : ι, g i) = g r * ∏ i : {i : ι // i ≠ r}, g i.val := by
    rw [← Finset.prod_subtype (univ.erase r) (by simp) g]
    exact (Finset.mul_prod_erase univ g (mem_univ r)).symm
  change ((t : ZMod 4) - 2) * (∏ i : ι, g i) -
    (t : ZMod 4) * (∏ i : {i : ι // i ≠ r}, g i.val) = 2
  rw [hprod]
  have hroot : g r = 1 := by simp [g, t]
  rw [hroot, one_mul]
  have htwo : ∀ s : Finset {i : ι // i ≠ r}, (2 : ZMod 4) * (∏ i ∈ s, g i.val) = 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ← mul_assoc]
      have hfactor : (2 : ZMod 4) * g i.val = 2 := by
        dsimp [g, t]
        push_cast
        have h : ∀ a b : ZMod 4, 2 * (2 * a + 1 - 2 * b) = 2 := by decide
        exact h _ _
      rw [hfactor, ih]
  have h2 : (-2 : ZMod 4) = 2 := by decide
  calc
    ((t : ZMod 4) - 2) * (∏ i : {i : ι // i ≠ r}, g i.val) -
        (t : ZMod 4) * (∏ i : {i : ι // i ≠ r}, g i.val) =
        (-2 : ZMod 4) * (∏ i : {i : ι // i ≠ r}, g i.val) := by ring
    _ = 2 := by rw [h2]; exact htwo univ

#print axioms odd_pair_obstruction

end Obstruction

section Coordinates

variable [CommRing R]

/-- Duplicate the base coordinates and carry the apex coordinate unchanged. -/
def pairConstantLift : (Option V → R) →ₗ[R] (OddVertex V → R) where
  toFun x
    | none => x none
    | some (_, v) => x (some v)
  map_add' x y := by
    funext a
    cases a <;> rfl
  map_smul' a x := by
    funext b
    cases b <;> rfl

end Coordinates

variable [DecidableEq V]

/-- The quotient in the coordinates of `pairConstantLift`, for base matrix M. -/
def pairQuotient [CommRing R] (M : Matrix V V R) (r : V) : Matrix (Option V) (Option V) R :=
  Matrix.of fun
    | none, none => 2
    | none, some j => if j = r then -2 else 0
    | some i, none => if i = r then -1 else 0
    | some i, some j => 2 * M i j + if i = r ∧ j = r then 1 else 0

section Laplacian

variable [Fintype V] [CommRing R]
variable (H : SimpleGraph V) (r : V) (extra : V → Prop)
variable [DecidableRel H.Adj] [DecidablePred extra]

private theorem adjMatrix_mulVec_pairConstant (x : Option V → R) (i : Fin 2) (v : V) :
    ((oddGraph H r extra).adjMatrix R *ᵥ pairConstantLift x) (copy i v) =
      (if v = r then x none else 0) +
        (2 * (H.adjMatrix R *ᵥ (fun w => x (some w))) v +
          (if internalEdge r extra v then x (some v) else 0)) := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Fintype.sum_option,
    Fintype.sum_prod_type_right]
  change (if (oddGraph H r extra).Adj (copy i v) none then (1 : R) else 0) * x none +
    (∑ w : V, ∑ j : Fin 2,
      (if (oddGraph H r extra).Adj (copy i v) (copy j w) then (1 : R) else 0) * x (some w)) = _
  have fiber (w : V) :
      (∑ j : Fin 2,
        (if (oddGraph H r extra).Adj (copy i v) (copy j w) then (1 : R) else 0) * x (some w)) =
        2 * ((if H.Adj v w then 1 else 0) * x (some w)) +
          (if w = v then (if internalEdge r extra v then x (some v) else 0) else 0) := by
    rw [Fin.sum_univ_two]
    by_cases hw : w = v
    · subst w
      have hi : i = 0 ∨ i = 1 := (Fin.forall_fin_two (p := fun j => j = 0 ∨ j = 1)).mpr
        ⟨Or.inl rfl, Or.inr rfl⟩ i
      rcases hi with rfl | rfl <;> by_cases he : internalEdge r extra v <;>
        simp [oddGraph_adj_copies, he]
    · by_cases ha : H.Adj v w
      · simp [oddGraph_adj_copies, hw, Ne.symm hw, ha, two_mul]
      · simp [oddGraph_adj_copies, hw, Ne.symm hw, ha]
  simp only [oddGraph_adj_copy_none, fiber, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hv : v = r <;> simp [hv]

/-- The odd graph's Laplacian intertwines the coordinate lift with the quotient. -/
theorem lapMatrix_mulVec_pairConstantLift (x : Option V → R) :
    (oddGraph H r extra).lapMatrix R *ᵥ pairConstantLift x =
      pairConstantLift (pairQuotient (H.lapMatrix R) r *ᵥ x) := by
  funext o
  rcases o with _ | ⟨i, v⟩
  · change ((oddGraph H r extra).lapMatrix R *ᵥ pairConstantLift x) none =
      (pairQuotient (H.lapMatrix R) r *ᵥ x) none
    rw [lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply, oddGraph_degree_apex]
    simp only [Nat.cast_ofNat, Matrix.mulVec, dotProduct, adjMatrix_apply, Fintype.sum_option,
      Fintype.sum_prod_type_right, Fin.sum_univ_two, pairQuotient, of_apply]
    change 2 * x none -
      ((if (oddGraph H r extra).Adj none none then (1 : R) else 0) * x none +
        ∑ w : V, ((if w = r then (1 : R) else 0) * x (some w) +
          (if w = r then (1 : R) else 0) * x (some w))) =
      2 * x none + ∑ w : V, (if w = r then (-2 : R) else 0) * x (some w)
    simp only [show ¬ (oddGraph H r extra).Adj none none from (oddGraph H r extra).irrefl,
      ite_false, zero_mul, zero_add, ite_mul, one_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · change ((oddGraph H r extra).lapMatrix R *ᵥ pairConstantLift x) (copy i v) =
      (pairQuotient (H.lapMatrix R) r *ᵥ x) (some v)
    rw [lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply,
      adjMatrix_mulVec_pairConstant H r extra x i v, oddGraph_degree_copy H r extra]
    have hquot :
        (pairQuotient (H.lapMatrix R) r *ᵥ x) (some v) =
          (if v = r then -x none else 0) +
            (2 * (H.lapMatrix R *ᵥ (fun w => x (some w))) v +
              (if v = r then x (some r) else 0)) := by
      simp only [pairQuotient, mulVec, dotProduct, Fintype.sum_option, of_apply,
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      by_cases hv : v = r <;> simp [hv, ite_mul, Finset.sum_ite_eq']
    rw [hquot, lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_mulVec_apply]
    change (((2 * H.degree v + (if v = r then 1 else 0) +
        (if internalEdge r extra v then 1 else 0) : ℕ) : R) * x (some v) - _) = _
    by_cases hv : v = r
    · subst v
      simp [internalEdge, Nat.cast_add, Nat.cast_mul]
      ring
    · by_cases he : internalEdge r extra v <;>
        simp [hv, he, Nat.cast_add, Nat.cast_mul] <;> ring

end Laplacian

section Determinant

variable [Fintype V] [CommRing R]

/-- The characteristic determinant evaluated at t. -/
private def pairQuotientCharDet (M : Matrix V V R) (r : V) (t : R) : R :=
  (Matrix.diagonal (fun _ => t) - pairQuotient M r).det

private theorem det_option_apex_row (A : Matrix (Option V) (Option V) R)
    (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  let e : (V ⊕ PUnit.{1}) ≃ Option V := (Equiv.optionEquivSumPUnit V).symm
  have he : A.submatrix e e =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none)
        0 (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext (i | i) (j | j) <;> simp [e, h]
  rw [← Matrix.det_submatrix_equiv_self e A, he, Matrix.det_fromBlocks_zero₂₁]
  simp [Matrix.det_unique, mul_comm]

/-- In a base matrix whose root column is supported at the root, the only
cofactor contribution is the root-principal minor. -/
private theorem det_root_column (A : Matrix V V R) (r : V)
    (h : ∀ i, i ≠ r → A i r = 0) :
    A.det = A r r * (A.submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val).det := by
  let e := Equiv.optionSubtypeNe r
  have h' (i : {i : V // i ≠ r}) : (Aᵀ.submatrix e e) none (some i) = 0 := h i i.property
  have hd := det_option_apex_row (Aᵀ.submatrix e e) h'
  have hsub : (Aᵀ.submatrix e e).submatrix some some =
      (A.submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val)ᵀ := rfl
  rw [Matrix.det_submatrix_equiv_self, hsub, Matrix.det_transpose, Matrix.det_transpose] at hd
  exact hd

/-- The quotient determinant is (t-2)D(t)-tC(t). Here D is the determinant
of tI-2M and C deletes the root row and root column from that same pencil.
No division by t or t-2 is needed. -/
private theorem pairQuotientCharDet_eq (M : Matrix V V R) (r : V) (t : R) :
    pairQuotientCharDet M r t =
      (t - 2) * (pencil M t).det -
        t * ((pencil M t).submatrix
          (Subtype.val : {i : V // i ≠ r} → V) Subtype.val).det := by
  let A := Matrix.diagonal (fun _ : Option V => t) - pairQuotient M r
  -- Adding the apex column to the root column restores the base pencil.
  let B := A.updateCol (some r) (fun i => A i (some r) + A i none)
  let B₀ := B.updateRow none (Pi.single none (t - 2))
  let B₁ := B.updateRow none (Pi.single (some r) 1)
  have h_col : B.det = A.det := Matrix.det_updateCol_add_self A (by simp)
  have h_base (i j : V) : B (some i) (some j) = pencil M t i j := by
    by_cases hj : j = r
    · subst j
      by_cases hi : i = r
      · simp [B, A, pairQuotient, pencil, hi, Matrix.diagonal_apply]
        ring
      · simp [B, A, pairQuotient, pencil, hi, Matrix.diagonal_apply]
    · simp [B, A, pairQuotient, pencil, hj, Matrix.diagonal_apply]
  have h_apex_col (i : V) : B (some i) none = if i = r then 1 else 0 := by
    by_cases hi : i = r <;>
      simp [B, A, pairQuotient, hi, Matrix.diagonal_apply]
  have h_row : B none = Pi.single none (t - 2) + t • Pi.single (some r) 1 := by
    funext j
    rcases j with _ | j
    · simp [B, A, pairQuotient, Matrix.diagonal_apply]
    · by_cases hj : j = r <;>
        simp [B, A, pairQuotient, hj, Matrix.diagonal_apply]
  have h_split : B.det = B₀.det + t * B₁.det := by
    calc
      B.det = (B.updateRow none (B none)).det := by rw [Matrix.updateRow_eq_self]
      _ = B₀.det + t * B₁.det := by
        rw [h_row, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have h₀ : B₀.det = (t - 2) * (pencil M t).det := by
    have h' (j : V) : B₀ none (some j) = 0 := by simp [B₀]
    have hsub : B₀.submatrix some some = pencil M t := by
      ext i j
      simpa [B₀] using h_base i j
    rw [det_option_apex_row B₀ h', hsub]
    simp [B₀]
  -- Swapping the apex and root columns makes the second term triangular
  -- at the apex and leaves the root-principal minor after expansion.
  let σ : Equiv.Perm (Option V) := Equiv.swap none (some r)
  let S := B₁.submatrix id σ
  let T := S.submatrix some some
  have h_swap : S.det = -B₁.det := by
    simp [S, σ, Matrix.det_permute']
  have h₁_row (j : V) : S none (some j) = 0 := by
    by_cases hj : j = r
    · subst j
      simp [S, σ, B₁]
    · have hn : some j ≠ some r := by simpa
      simp [S, σ, B₁, Equiv.swap_apply_of_ne_of_ne, hn]
  have h_top : S none none = 1 := by simp [S, σ, B₁]
  have h₁_col (i : V) : T i r = if i = r then 1 else 0 := by
    simpa [T, S, σ, B₁] using h_apex_col i
  let omitRoot : {i : V // i ≠ r} → V := Subtype.val
  have hminor : T.submatrix omitRoot omitRoot = (pencil M t).submatrix omitRoot omitRoot := by
    ext i j
    have hn : some j.val ≠ some r := by simpa using j.property
    simpa [T, S, σ, B₁, omitRoot, Equiv.swap_apply_of_ne_of_ne, hn] using h_base i.val j.val
  have h₁ : S.det =
      ((pencil M t).submatrix (Subtype.val : {i : V // i ≠ r} → V) Subtype.val).det := by
    rw [det_option_apex_row S h₁_row, h_top, one_mul]
    change T.det = _
    rw [det_root_column T r (fun i hi => (h₁_col i).trans (ite_eq_right hi)), h₁_col]
    change (if r = r then 1 else 0) * (T.submatrix omitRoot omitRoot).det = _
    rw [hminor]
    simp [omitRoot]
  change A.det = _
  rw [← h_col, h_split, h₀, ← neg_neg B₁.det, ← h_swap, h₁]
  ring

end Determinant

/-- The root-pair eigenvalue is excluded from the quotient by residue 2 modulo 4. -/
private theorem pairQuotientCharDet_mod_four [Fintype V] (M : Matrix V V ℤ) (r : V) :
    pairQuotientCharDet M r (2 * M r r + 1) % 4 = 2 := by
  rw [pairQuotientCharDet_eq]
  exact odd_pair_obstruction M r

/-- The obstruction applies at the actual root-pair coefficient of the graph. -/
private theorem rootPair_pairQuotientCharDet_mod_four [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V) (extra : V → Prop) [DecidablePred extra] :
    pairQuotientCharDet (H.lapMatrix ℤ) r (pairEigenvalue H r extra r : ℤ) % 4 = 2 := by
  have ht : (pairEigenvalue H r extra r : ℤ) = 2 * H.lapMatrix ℤ r r + 1 := by
    simp [pairEigenvalue, internalEdge, lapMatrix, degMatrix, adjMatrix_apply,
      Nat.cast_add, Nat.cast_mul]
  rw [ht]
  exact pairQuotientCharDet_mod_four (H.lapMatrix ℤ) r

section RealQuotient

noncomputable section

variable [Fintype V]

/-- The change of coordinates multiplies the apex coordinate by 1/√2. -/
private def quotientApexScale : (Matrix (Option V) (Option V) ℝ)ˣ where
  val := diagonal fun i => i.elim (Real.sqrt 2)⁻¹ (fun _ => 1)
  inv := diagonal fun i => i.elim (Real.sqrt 2) (fun _ => 1)
  val_inv := by
    rw [diagonal_mul_diagonal', ← diagonal_one]
    congr 1
    funext i
    cases i <;> simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  inv_val := by
    rw [diagonal_mul_diagonal', ← diagonal_one]
    congr 1
    funext i
    cases i <;> simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

/-- The quotient in pair-value coordinates is conjugate to the symmetric rank-one update. -/
private theorem pairQuotient_apex_similarity (M : Matrix V V ℝ) (r : V) :
    let e : Option V ≃ V ⊕ Unit := Equiv.optionEquivSumPUnit V
    let S := quotientApexScale (V := V)
    (S : Matrix _ _ ℝ) * pairQuotient M r * (↑(S⁻¹) : Matrix _ _ ℝ) =
      reindex e.symm e.symm (apexRankOne (2 • M) r (-Real.sqrt 2)) := by
  dsimp only
  have hsq : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  change diagonal (fun i : Option V => i.elim (Real.sqrt 2)⁻¹ (fun _ => 1)) *
      pairQuotient M r * diagonal (fun i : Option V => i.elim (Real.sqrt 2) (fun _ => 1)) = _
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [Option.elim, pairQuotient, of_apply, reindex_apply,
      Equiv.symm_symm, submatrix_apply, Equiv.optionEquivSumPUnit_none, apexRankOne,
      Matrix.add_apply, fromBlocks_apply₂₂, Matrix.zero_apply, vecMulVec_apply, apexDirection, Sum.elim_inr]
    rw [neg_mul_neg, hsq, zero_add]
    field_simp
  · by_cases hj : j = r
    · simp [hj, pairQuotient, apexRankOne, apexDirection, vecMulVec_apply]
      field_simp
      linarith only [hsq]
    · simp [hj, pairQuotient, apexRankOne, apexDirection, vecMulVec_apply]
  · by_cases hi : i = r <;>
      simp [hi, pairQuotient, apexRankOne, apexDirection, vecMulVec_apply]
  · by_cases hi : i = r <;> by_cases hj : j = r <;>
      simp [hi, hj, pairQuotient, apexRankOne, apexDirection, vecMulVec_apply, two_mul]

theorem pairQuotient_charpoly_apexRankOne (M : Matrix V V ℝ) (r : V) :
    (pairQuotient M r).charpoly = (apexRankOne (2 • M) r (-Real.sqrt 2)).charpoly := by
  calc
    _ = ((quotientApexScale (V := V) : Matrix _ _ ℝ) * pairQuotient M r *
        (↑((quotientApexScale (V := V))⁻¹) : Matrix _ _ ℝ)).charpoly := by
      simpa only [← coe_units_inv] using (Matrix.charpoly_units_conj (quotientApexScale (V := V))
        (pairQuotient M r)).symm
    _ = _ := by rw [pairQuotient_apex_similarity, Matrix.charpoly_reindex]

omit [Fintype V] in
private theorem map_pairQuotient (M : Matrix V V ℤ) (r : V) :
    (pairQuotient M r).map (Int.castRingHom ℝ) =
      pairQuotient (M.map (Int.castRingHom ℝ)) r := by
  ext i j
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [pairQuotient]

private theorem map_lapMatrix (H : SimpleGraph V) [DecidableRel H.Adj] :
    (H.lapMatrix ℤ).map (Int.castRingHom ℝ) = H.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j <;> by_cases hadj : H.Adj i j <;>
    simp [lapMatrix, degMatrix, adjMatrix_apply, hij, hadj]

private theorem pairQuotient_eq_cast (H : SimpleGraph V) [DecidableRel H.Adj] (r : V) :
    (pairQuotient (H.lapMatrix ℤ) r).map (Int.castRingHom ℝ) =
      pairQuotient (H.lapMatrix ℝ) r := by
  rw [map_pairQuotient, map_lapMatrix]

/-- Residue 2 for the integral determinant excludes the root-pair label over ℝ. -/
theorem rootPair_not_mem_quotient_spectrum (H : SimpleGraph V) [DecidableRel H.Adj]
    (r : V) (extra : V → Prop) [DecidablePred extra] :
    (pairEigenvalue H r extra r : ℝ) ∉ spectrum ℝ (pairQuotient (H.lapMatrix ℝ) r) := by
  let t := pairEigenvalue H r extra r
  have hmod := rootPair_pairQuotientCharDet_mod_four H r extra
  change pairQuotientCharDet (H.lapMatrix ℤ) r (t : ℤ) % 4 = 2 at hmod
  have hn : pairQuotientCharDet (H.lapMatrix ℤ) r (t : ℤ) ≠ 0 := by
    intro hz
    rw [hz] at hmod
    norm_num at hmod
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  change pairQuotientCharDet (H.lapMatrix ℝ) r (t : ℝ) ≠ 0
  have hcast : (Int.castRingHom ℝ) (pairQuotientCharDet (H.lapMatrix ℤ) r (t : ℤ)) =
      pairQuotientCharDet (H.lapMatrix ℝ) r (t : ℝ) := by
    unfold pairQuotientCharDet
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub, Matrix.diagonal_map,
      pairQuotient_eq_cast] <;> simp
  rw [← hcast]
  change (↑(pairQuotientCharDet (H.lapMatrix ℤ) r (t : ℤ)) : ℝ) ≠ 0
  exact_mod_cast hn

end

end RealQuotient

end D5.S3.Combinatorics.SpectralGraph.Aguilar
