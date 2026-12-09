/- GID: D5/S3/Quantum/Information/GramGeometry/QutritByNPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/QutritByNPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact attained purity of the full flat real three-by-n product statistics fiber. -/

import D5.S3.Quantum.Foundation.RectangularSkewPurity
import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.QuadraticForms.SignedSkewPolynomial
import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Set
open scoped InnerProductSpace BigOperators Quaternion

namespace D5.S3.Quantum.Information.GramGeometry.QutritByNPurity

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Foundation.RectangularSkewPurity (Flat2 flat_psd_iff_skew_contraction)
open D5.S3.QuadraticForms.SignedSkewPolynomial (exists_continuous_odd_of_skewFamily)
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds (skew_trace_defect_lower)
private abbrev coordinates : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)

private abbrev basisUnit (i : Fin 4) : ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm (Pi.single i 1)

/-- The coordinate matrix of quaternion multiplication with the two inputs
restricted to their initial coordinate subspaces. -/
private def factor {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) :
    Matrix (Fin 4) (Fin m × Fin n) ℝ :=
  fun k ij =>
    QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)
      ((QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm
          (Pi.single (Fin.castLE hm ij.1) 1) *
        (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm
          (Pi.single (Fin.castLE hn ij.2) 1)) k

private theorem coordinates_norm (q : ℍ[ℝ]) :
    coordinates q ⬝ᵥ coordinates q = Quaternion.normSq q := by
  simp [dotProduct, Fin.sum_univ_four, Quaternion.normSq_def', pow_two]

private theorem coordinates_basis_sum {m : ℕ} (hm : m ≤ 4) (u : Fin m → ℝ) :
    coordinates (∑ i, u i • basisUnit (Fin.castLE hm i)) =
      Function.extend (Fin.castLEEmb hm) u 0 := by
  classical
  let e := Fin.castLEEmb hm
  have h (i : Fin m) : coordinates (basisUnit (Fin.castLE hm i)) = Pi.single (Fin.castLE hm i) 1 :=
    coordinates.apply_symm_apply _
  simp only [map_sum, map_smul, h]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  change (∑ i : Fin m, if k = e i then u i else 0) = Function.extend e u 0 k
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [e.injective.extend_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun he => hj (e.injective he.symm))
    · simp
  · have hv : Function.extend e u 0 k = 0 :=
      Function.extend_apply' (f := e) u 0 k hk
    rw [hv]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hki => hk ⟨i, hki.symm⟩)

private theorem extension_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (u : α → ℝ) :
    Function.extend e u 0 ⬝ᵥ Function.extend e u 0 = u ⬝ᵥ u := by
  classical
  let v := Function.extend e u 0
  change ∑ k, v k * v k = ∑ i, u i * u i
  calc
    _ = ∑ k ∈ Finset.univ.map e, v k * v k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hz : v k = 0 := Function.extend_apply' (f := e) u 0 k
        (fun ⟨i, hi⟩ => hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩))
      rw [hz, mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      simp only [v, e.injective.extend_apply]

private theorem factor_mulVec {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    factor hm hn *ᵥ productVector u v =
      coordinates ((∑ i, u i • basisUnit (Fin.castLE hm i)) *
        (∑ j, v j • basisUnit (Fin.castLE hn j))) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, productVector, factor, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Rectangular quaternion coordinate restrictions retain the product norm,
including when one of the two input dimensions is zero. -/
private theorem factor_norm (m n : Fin 5) (u : Fin m.val → ℝ) (v : Fin n.val → ℝ) :
    let w := factor (Nat.le_of_lt_succ m.isLt) (Nat.le_of_lt_succ n.isLt) *ᵥ productVector u v
    w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  dsimp only
  rw [factor_mulVec, coordinates_norm, map_mul, ← coordinates_norm, ← coordinates_norm,
    coordinates_basis_sum, coordinates_basis_sum, extension_dotProduct, extension_dotProduct]

/-- Right multiplication by one standard quaternion unit, expressed on all
four coordinates of the left input. -/
private def rightSlice (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k i => factor (m := 4) (n := 4) le_rfl le_rfl k (i,j)

/-- A unit right input makes the full left-coordinate matrix coisometric. -/
private theorem rightSlice_coisometry (j : Fin 4) :
    let A := rightSlice j
    A * Aᵀ = 1 := by
  dsimp only
  let R (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ := fun k i => coordinates (basisUnit i * q) k
  have hsum (u : Fin 4 → ℝ) : (∑ i, u i • basisUnit i) = coordinates.symm u := by
    apply coordinates.injective
    rw [coordinates.apply_symm_apply, map_sum]
    simp only [map_smul, coordinates.apply_symm_apply]
    funext k
    simp [Pi.single_apply, mul_ite]
  have hmul (q : ℍ[ℝ]) (u : Fin 4 → ℝ) :
      R q *ᵥ u = coordinates (coordinates.symm u * q) := by
    rw [← hsum u, Finset.sum_mul]
    funext k
    simp only [R, Matrix.mulVec, dotProduct, Algebra.smul_mul_assoc, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hnorm (q : ℍ[ℝ]) (u : Fin 4 → ℝ) :
      (R q *ᵥ u) ⬝ᵥ (R q *ᵥ u) = Quaternion.normSq q * (u ⬝ᵥ u) := by
    rw [hmul, coordinates_norm, map_mul, ← coordinates_norm, coordinates.apply_symm_apply, mul_comm]
  have gram (q : ℍ[ℝ]) : (R q)ᵀ * R q = Quaternion.normSq q • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have hdiag (i : Fin 4) : (R q).col i ⬝ᵥ (R q).col i = Quaternion.normSq q := by
      simpa [Matrix.mulVec_single_one] using hnorm q (Pi.single i 1)
    ext i k
    change (R q).col i ⬝ᵥ (R q).col k = Quaternion.normSq q * (1 : Matrix (Fin 4) (Fin 4) ℝ) i k
    by_cases hik : i = k
    · subst k
      simpa using hdiag i
    · have h := hnorm q (Pi.single i 1 + Pi.single k 1)
      simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct, dotProduct_add,
        single_one_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne (Ne.symm hik), zero_add, add_zero] at h
      rw [Matrix.one_apply_ne hik, mul_zero]
      linarith only [h, hdiag i, hdiag k, dotProduct_comm ((R q).col k) ((R q).col i)]
  have hj : Quaternion.normSq (basisUnit j) = 1 := by
    rw [← coordinates_norm, coordinates.apply_symm_apply]
    simp
  have hR : rightSlice j = R (basisUnit j) := rfl
  rw [hR]
  exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp
    (by simpa only [hj, one_smul] using gram (basisUnit j))

private abbrev ProductBlockState (ι κ : Type*) := Matrix (ι × κ) (ι × κ) ℝ

private def FlatProductQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ] (B : ProductBlockState ι κ) : Prop :=
  ∀ u v,
    let w := productVector u v
    w ⬝ᵥ (B *ᵥ w) = (u ⬝ᵥ u) * (v ⬝ᵥ v)

private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e).trace = M.trace := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    e.sum_comp (fun i => M i i)

private theorem quadratic_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (x : α → ℝ) :
    x ⬝ᵥ (M.submatrix e e *ᵥ x) = (x ∘ e.symm) ⬝ᵥ (M *ᵥ (x ∘ e.symm)) := by
  rw [Matrix.submatrix_mulVec_equiv M x e e]
  rw [comp_equiv_symm_dotProduct]

private theorem trace_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem dotProduct_split {α β : Type*} [Fintype α] [Fintype β]
    (x y : α ⊕ β → ℝ) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem quadratic_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (x : α ⊕ β → ℝ) :
    x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, dotProduct_split]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

private theorem blocks_psd {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,fun x => ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]
  · rw [star_trivial, quadratic_fromBlocks]
    have ha := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hd := hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa only [star_trivial] using add_nonneg ha hd

/-- Join matrices on disjoint sets of right-factor coordinates. -/
private def sumState {ι α β : Type*} (A : ProductBlockState ι α) (D : ProductBlockState ι β) : ProductBlockState ι (α ⊕ β) :=
  let e := Equiv.prodSumDistrib ι α β
  (Matrix.fromBlocks A 0 0 D).submatrix e e

/-- The sum preserves raw flatness and adds the traces of the squares. -/
private theorem sum_attainment {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (A : ProductBlockState ι α) (D : ProductBlockState ι β) :
    let B := sumState A D
    A.PosSemidef → D.PosSemidef → FlatProductQuadratic A → FlatProductQuadratic D →
    B.PosSemidef ∧ FlatProductQuadratic B ∧ (B*B).trace = (A*A).trace + (D*D).trace := by
  dsimp only
  intro hA hD hAf hDf
  let e := Equiv.prodSumDistrib ι α β
  let T := Matrix.fromBlocks A 0 0 D
  let B := T.submatrix e e
  change B.PosSemidef ∧ FlatProductQuadratic B ∧ (B*B).trace = (A*A).trace + (D*D).trace
  refine ⟨(blocks_psd hA hD).submatrix e, ?_, ?_⟩
  · intro u v
    dsimp only [B]
    rw [quadratic_submatrix_equiv e, quadratic_fromBlocks]
    have hleft : (productVector u v ∘ e.symm) ∘ Sum.inl = productVector u (v ∘ Sum.inl) := by
      funext x
      rcases x with ⟨i,j⟩
      rfl
    have hright : (productVector u v ∘ e.symm) ∘ Sum.inr = productVector u (v ∘ Sum.inr) := by
      funext x
      rcases x with ⟨i,j⟩
      rfl
    rw [hleft, hright, hAf, hDf, ← mul_add, ← dotProduct_split]
  · dsimp only [B,T]
    rw [Matrix.submatrix_mul_equiv _ _ e e e, trace_submatrix_equiv e,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact trace_fromBlocks _ _

/-- Relabel the right-factor coordinates of a product matrix. -/
private def reindexState {ι α β : Type*} (e : α ≃ β) (B : ProductBlockState ι β) : ProductBlockState ι α :=
  let e' := (Equiv.refl ι).prodCongr e
  B.submatrix e' e'

/-- Relabeling preserves the raw product condition, trace of the square. -/
private theorem reindex_attainment {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : α ≃ β) (B : ProductBlockState ι β) :
    let A := reindexState e B
    B.PosSemidef → FlatProductQuadratic B →
    A.PosSemidef ∧ FlatProductQuadratic A ∧ (A*A).trace = (B*B).trace := by
  dsimp only
  intro hP hF
  let e' := (Equiv.refl ι).prodCongr e
  let A := B.submatrix e' e'
  change A.PosSemidef ∧ FlatProductQuadratic A ∧ (A*A).trace = (B*B).trace
  refine ⟨hP.submatrix e', ?_, ?_⟩
  · intro u v
    dsimp only [A]
    rw [quadratic_submatrix_equiv e']
    have h : productVector u v ∘ e'.symm = productVector u (v ∘ e.symm) := rfl
    rw [h,hF,comp_equiv_dotProduct_comp_equiv]
  · dsimp only [A]
    rw [Matrix.submatrix_mul_equiv _ _ e' e' e', trace_submatrix_equiv e']

section

/-- Restrict the second quaternion input to its first r real coordinates. -/
private def residualFactor (r : ℕ) (hr : r ≤ 4) : Matrix (Fin 4) (Fin 3 × Fin r) ℝ :=
  factor (by decide : 3 ≤ 4) hr

private def residualPurity (r : ℕ) : ℝ := 2 * (r : ℝ)^2 + r

/-- The selected right coordinates omit distinct output rows under reversal. -/
private def omittedRows (r : ℕ) (hr : r ≤ 4) : Finset (Fin 4) :=
  Finset.univ.map ((Fin.castLEEmb hr).trans Fin.revPerm.toEmbedding)

private def rowCounts (r : ℕ) (hr : r ≤ 4) (a : Fin 4) : ℝ :=
  (r : ℝ) - if a ∈ omittedRows r hr then 1 else 0

private def lastColumnSign (a : Fin 4) : ℝ :=
  if a.val < 2 then -1 else 1

/-- Left multiplication by the last quaternion unit reverses the coordinates,
with minus signs on the scalar and first imaginary coordinates. -/
private theorem last_left_unit_coordinates (q : ℍ[ℝ]) (a : Fin 4) :
    coordinates (basisUnit (Fin.last 3) * q) a = lastColumnSign a * coordinates q a.rev := by
  have hk : basisUnit (Fin.last 3) = (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
    ext <;> norm_num [basisUnit, QuaternionAlgebra.equivTuple_symm_apply, Pi.single_apply, Fin.last]
  rw [hk]
  fin_cases a <;>
    norm_num [coordinates, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, lastColumnSign, Fin.rev]

private theorem last_left_column_product (j a b : Fin 4) :
    rightSlice j a (Fin.last 3) * rightSlice j b (Fin.last 3) =
      if a = b then (if a = j.rev then 1 else 0) else 0 := by
  have hcol (i : Fin 4) :
      rightSlice j i (Fin.last 3) = lastColumnSign i * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i.rev := by
    change coordinates (basisUnit (Fin.last 3) * basisUnit j) i = _
    rw [last_left_unit_coordinates, coordinates.apply_symm_apply]
  have heq (i : Fin 4) : i.rev = j ↔ i = j.rev := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h
  simp only [hcol, Pi.single_apply, heq]
  by_cases hab : a = b
  · subst b
    by_cases ha : a = j.rev
    · simp only [ite_true, ha, mul_one, lastColumnSign]
      split <;> norm_num
    · simp [ha]
  · by_cases ha : a = j.rev
    · have hb : b ≠ j.rev := fun h => hab (ha.trans h.symm)
      simp [ha, hb, Ne.symm hb]
    · simp [ha, hab]

private theorem first_three_left_columns (j a b : Fin 4) :
    (∑ i : Fin 3, rightSlice j a i.castSucc * rightSlice j b i.castSucc) =
      if a = b then 1 - (if a = j.rev then 1 else 0) else 0 := by
  have h := congrFun (congrFun (rightSlice_coisometry j) a) b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
  simp only [Matrix.transpose_apply, last_left_column_product, Matrix.one_apply] at h
  by_cases hab : a = b
  · simp only [hab, ite_true] at h ⊢
    linarith
  · simpa only [ite_eq_right hab, add_zero] using h

private theorem residual_row_gram (r : ℕ) (hr : r ≤ 4) :
    let G := residualFactor r hr
    G * Gᵀ = Matrix.diagonal (rowCounts r hr) := by
  dsimp only
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  change (∑ j : Fin r, ∑ i : Fin 3, rightSlice (Fin.castLE hr j) a i.castSucc *
    rightSlice (Fin.castLE hr j) b i.castSucc) = _
  simp only [first_three_left_columns]
  by_cases hab : a = b
  · subst b
    simp only [ite_true, Matrix.diagonal_apply_eq, Finset.sum_sub_distrib, rowCounts]
    have hindicator :
        (∑ j : Fin r, if a = (Fin.castLE hr j).rev then (1 : ℝ) else 0) =
          ∑ b ∈ omittedRows r hr, if a = b then 1 else 0 := by
      rw [omittedRows, Finset.sum_map]
      rfl
    rw [hindicator]
    simp
  · simp [hab]

private theorem residual_gram_purity (r : ℕ) (hr : r ≤ 4) :
    let G := residualFactor r hr
    let B := Gᵀ * G
    (B*B).trace = residualPurity r := by
  dsimp only
  let G := residualFactor r hr
  change (Gᵀ * G * (Gᵀ * G)).trace = residualPurity r
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G Gᵀ G, Matrix.trace_mul_comm,
    Matrix.mul_assoc (G * Gᵀ) G Gᵀ, residual_row_gram]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  let missing := omittedRows r hr
  have hcard : missing.card = r := by simp [missing, omittedRows]
  have hcount : (∑ a : Fin 4, if a ∈ missing then (1 : ℝ) else 0) = r := by
    rw [← Finset.sum_filter]
    simp [hcard]
  have hsquare (a : Fin 4) :
      rowCounts r hr a * rowCounts r hr a =
        (r : ℝ)^2 + (1 - 2 * r) * (if a ∈ missing then 1 else 0) := by
    by_cases ha : a ∈ missing <;> simp only [rowCounts, ← show missing = omittedRows r hr by rfl,
      ha, ite_true, ite_false] <;> ring
  change (∑ a : Fin 4, rowCounts r hr a * rowCounts r hr a) = residualPurity r
  simp_rw [hsquare]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
  simp [residualPurity]
  ring

private abbrev TripletState (ι : Type*) := Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ

private abbrev FlatRaw {ι : Type*} [Fintype ι] (B : TripletState ι) : Prop :=
  FlatProductQuadratic B

private theorem residual_attainment (r : ℕ) (h : r ≤ 4) :
    ∃ B : TripletState (Fin r), B.PosSemidef ∧ FlatRaw B ∧
      (B*B).trace = residualPurity r := by
  let G := residualFactor r h
  let B := Gᵀ*G
  have hpsd : B.PosSemidef := by
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  refine ⟨B,hpsd,?_ ,residual_gram_purity r h⟩
  intro u v
  dsimp only [B]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact factor_norm 3 ⟨r, Nat.lt_succ_of_le h⟩ u v

/-- Raw all-size lower witness on the uniform real product fiber for three by n. -/
private theorem all_size_attainment (n : ℕ) :
    ∃ B : TripletState (Fin n), B.PosSemidef ∧ FlatRaw B ∧
      (B*B).trace = 36 * (n / 4 : ℕ) + residualPurity (n % 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 4
      · have hm : n % 4 = n := Nat.mod_eq_of_lt hn
        have hd : n / 4 = 0 := Nat.div_eq_of_lt hn
        rw [hm,hd,Nat.cast_zero,mul_zero,zero_add]
        exact residual_attainment n hn.le
      · have hl : n - 4 < n := by omega
        obtain ⟨A,hAp,hAf,hAt⟩ := residual_attainment 4 (le_refl _)
        obtain ⟨D,hDp,hDf,hDt⟩ := ih (n-4) hl
        let B := sumState A D
        obtain ⟨hBp,hBf,hBt⟩ := sum_attainment A D hAp hDp hAf hDf
        have hn' : 4 + (n-4) = n := by omega
        let e : Fin n ≃ Fin 4 ⊕ Fin (n-4) :=
          (finCongr hn').symm.trans finSumFinEquiv.symm
        let C := reindexState e B
        obtain ⟨hCp,hCf,hCt⟩ := reindex_attainment e B hBp hBf
        refine ⟨C,hCp,hCf,?_⟩
        have hm : (n-4) % 4 = n % 4 := by omega
        have hd : (n-4) / 4 + 1 = n / 4 := by omega
        rw [hCt,hBt,hAt,hDt,hm,← hd,Nat.cast_add]
        norm_num [residualPurity]
        ring

private theorem flatRaw_trace {ι : Type*} [Fintype ι] (B : TripletState ι) (hF : FlatRaw B) :
    B.trace = 3 * (Fintype.card ι : ℝ) := by
  classical
  have hdiag (p : Fin 3 × ι) : B p p = 1 := by
    obtain ⟨i,j⟩ := p
    have hp : productVector (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
        Pi.single (i,j) 1 := by
      ext ⟨a,b⟩
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [productVector, Prod.mk.injEq, ha, hb, Ne.symm, eq_comm]
    have hx := hF (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    dsimp only at hx
    rw [hp] at hx
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hx
  simp [Matrix.trace, hdiag, Fintype.card_prod]

/-- The all-size witness as a trace-one density matrix on the same product fiber. -/
private theorem normalized_all_size_attainment (n : ℕ) (hn : 0 < n) :
    ∃ ρ : TripletState (Fin n), ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ (u : Fin 3 → ℝ) (v : Fin n → ℝ),
        let w := productVector u v
        w ⬝ᵥ (ρ *ᵥ w) = (3 * (n : ℝ))⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))) ∧
      (ρ*ρ).trace = (36 * (n / 4 : ℕ) + residualPurity (n % 4)) / (3 * (n : ℝ))^2 := by
  obtain ⟨B,hP,hF,ht⟩ := all_size_attainment n
  let d := 3 * (n : ℝ)
  have hdn : 0 < d := by positivity
  let ρ := d⁻¹ • B
  refine ⟨ρ,hP.smul (inv_nonneg.mpr hdn.le),?_,?_,?_⟩
  · dsimp only [ρ]
    rw [Matrix.trace_smul, smul_eq_mul, flatRaw_trace B hF, Fintype.card_fin,
      inv_mul_cancel₀ hdn.ne']
  · intro u v
    dsimp only [ρ]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hF]
  · dsimp only [ρ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ht]
    change d⁻¹ * d⁻¹ * _ = _ / d^2
    rw [← pow_two, inv_pow, div_eq_mul_inv, mul_comm]

end

section

/-- If a nonnegative quadratic form on real three-space reaches b on the unit
circle of every plane, its trace is at least 2b. -/
private theorem two_mul_le_trace {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.PosSemidef) (c : ℝ)
    (hplane : ∀ (u v : Fin 3 → ℝ), u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      ∃ a b : ℝ, a^2 + b^2 = 1 ∧
        c ≤ (a • u + b • v) ⬝ᵥ (Q *ᵥ (a • u + b • v))) :
    2*c ≤ Q.trace := by
  let H := hQ.isHermitian
  let V (i : Fin 3) : Fin 3 → ℝ := H.eigenvectorBasis i
  let E := H.eigenvalues
  have eig (i : Fin 3) : Q *ᵥ V i = E i • V i := H.mulVec_eigenvectorBasis i
  have hinner (i j : Fin 3) : V j ⬝ᵥ V i = if i = j then (1 : ℝ) else 0 := by
    simpa only [V, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (orthonormal_iff_ite.mp H.eigenvectorBasis.orthonormal i j)
  have hpair (i j : Fin 3) (hij : i ≠ j) : c ≤ max (E i) (E j) := by
    have hi : V i ⬝ᵥ V i = 1 := by simp [hinner i i]
    have hj : V j ⬝ᵥ V j = 1 := by simp [hinner j j]
    have hcross : V i ⬝ᵥ V j = 0 := by simp [hinner j i, Ne.symm hij]
    have hrev : V j ⬝ᵥ V i = 0 := by simp [hinner i j, hij]
    obtain ⟨a,b,hab,hq⟩ := hplane (V i) (V j) hi hj hcross
    have he : (a • V i + b • V j) ⬝ᵥ (Q *ᵥ (a • V i + b • V j)) =
        a^2 * E i + b^2 * E j := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, eig, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hi, hj, hcross, hrev]
      ring
    rw [he] at hq
    let d := max (E i) (E j)
    have ha := mul_le_mul_of_nonneg_left (le_max_left (E i) (E j)) (sq_nonneg a)
    have hb := mul_le_mul_of_nonneg_left (le_max_right (E i) (E j)) (sq_nonneg b)
    change a^2 * E i ≤ a^2 * d at ha
    change b^2 * E j ≤ b^2 * d at hb
    have hd : a^2*d+b^2*d = d := by rw [← add_mul, hab, one_mul]
    exact hq.trans ((add_le_add ha hb).trans_eq hd)
  have hnon (i : Fin 3) : 0 ≤ E i := hQ.eigenvalues_nonneg i
  have ha := le_max_iff.mp (hpair 0 1 (by decide))
  have hb := le_max_iff.mp (hpair 0 2 (by decide))
  have hc := le_max_iff.mp (hpair 1 2 (by decide))
  have ht : Q.trace = E 0 + E 1 + E 2 := by
    simpa only [E, Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id_eq] using H.trace_eq_sum_eigenvalues
  rw [ht]
  rcases ha with ha | ha
  · rcases hc with hc | hc
    · linarith [hnon 2]
    · linarith [hnon 1]
  · rcases hb with hb | hb
    · linarith [hnon 2]
    · linarith [hnon 0]

end

section

/-- A continuous odd readout has a zero on any semicircle parametrized by
two vectors. Orthogonality is needed only to interpret the coefficients
as unit length in the span. -/
private theorem continuous_odd_zero_on_semicircle (f : (Fin 3 → ℝ) → ℝ)
    (hf : Continuous f) (hodd : ∀ u, f (-u) = -f u) (u v : Fin 3 → ℝ) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ f (a • u+b • v)=0 := by
  let g (t : ℝ) := f (t • u + Real.sqrt (1 - t^2) • v)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hlo : g (-1) = -f u := by
    simp [g, neg_smul, hodd]
  have hhi : g 1 = f u := by simp [g]
  have hzero : (0 : ℝ) ∈ Set.uIcc (g (-1)) (g 1) := by
    rw [hlo, hhi, Set.uIcc, Set.mem_Icc]
    by_cases h : 0 ≤ f u
    · exact ⟨(min_le_left _ _).trans (neg_nonpos.mpr h), h.trans (le_max_right _ _)⟩
    · have hh := le_of_not_ge h
      exact ⟨(min_le_right _ _).trans hh, (neg_nonneg.mpr hh).trans (le_max_left _ _)⟩
  obtain ⟨t, ht, hz⟩ := intermediate_value_uIcc hg.continuousOn hzero
  have hs : t ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
  refine ⟨t, Real.sqrt (1 - t^2), ?_, hz⟩
  have ht1 : 0 ≤ 1 - t^2 := by
    have h := mul_nonneg (show 0 ≤ 1+t by linarith [hs.1])
      (show 0 ≤ 1-t by linarith [hs.2])
    nlinarith
  rw [Real.sq_sqrt ht1]
  ring

/-- The two-plane trace estimate can be applied to a continuous signed kernel
whose zeros on unit vectors carry a quadratic loss of at least c. -/
private theorem two_mul_le_trace_of_signed_zeros {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.PosSemidef) (c : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : Continuous f) (hodd : ∀ u, f (-u) = -f u)
    (hzero : ∀ w, w ⬝ᵥ w = 1 → f w = 0 → c ≤ w ⬝ᵥ (Q *ᵥ w)) :
    2*c ≤ Q.trace := by
  apply two_mul_le_trace hQ c
  intro u v hu hv huv
  obtain ⟨a,b,hunit,hf0⟩ := continuous_odd_zero_on_semicircle f hf hodd u v
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hn : (a • u + b • v) ⬝ᵥ (a • u + b • v) = 1 := by
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, hv, huv, hvu]
    nlinarith
  exact ⟨a,b,hunit,hzero _ hn hf0⟩

end

section

private theorem orthogonal_unit (s : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ s = 0 := by
  by_cases h : s 0 = 0 ∧ s 1 = 0
  · refine ⟨![1,0,0], by simp, ?_⟩
    simpa [Matrix.vecHead] using h.1
  · let z : Fin 3 → ℝ := ![-s 1, s 0, 0]
    have hz : z ⬝ᵥ s = 0 := by
      simp [z, Matrix.vecHead, Matrix.vecTail, Fin.succ]
      ring
    have hzz : 0 < z ⬝ᵥ z := by
      have hp : 0 < (s 1)^2 + (s 0)^2 := by
        by_contra! hle
        have h0 : s 0 = 0 := by nlinarith [sq_nonneg (s 1)]
        have h1 : s 1 = 0 := by nlinarith [sq_nonneg (s 0)]
        exact h ⟨h0,h1⟩
      simpa [z, Matrix.vec3_dotProduct, pow_two] using hp
    let d := Real.sqrt (z ⬝ᵥ z)
    have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hzz)
    refine ⟨d⁻¹ • z, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hd2 : z ⬝ᵥ z = d^2 := (Real.sq_sqrt hzz.le).symm
      rw [hd2]
      field_simp
    · rw [smul_dotProduct, hz, smul_zero]

private theorem frame_for_unit (s : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) :
    ∃ u v : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧ u ⨯₃ v = s := by
  obtain ⟨u, hu, hus⟩ := orthogonal_unit s
  have hsu : s ⬝ᵥ u = 0 := by rw [dotProduct_comm, hus]
  refine ⟨u, s ⨯₃ u, hu, ?_, dot_cross_self s u, ?_⟩
  · rw [cross_dot_cross, hs, hu, hus, hsu]
    ring
  · rw [cross_cross_eq_smul_sub_smul', hu, hsu, one_smul, zero_smul, sub_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "QState" => Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ

private def planeMatrix (u v : Fin 3 → ℝ) :
    Matrix (Fin 3 × ι) (ι ⊕ ι) ℝ := fun i j =>
  Sum.elim (fun k => if i.2 = k then u i.1 else 0)
    (fun k => if i.2 = k then v i.1 else 0) j

private theorem planeMatrix_mulVec (u v : Fin 3 → ℝ) (a b : ℝ) (x : ι → ℝ) :
    planeMatrix u v *ᵥ Sum.elim (a • x) (b • x) = productVector (a • u + b • v) x := by
  ext ⟨i,j⟩
  simp [mulVec, dotProduct, Fintype.sum_sum_type, planeMatrix, productVector,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply, ite_mul]
  ring

private theorem planeFlat (C : QState) (hC : FlatRaw C)
    (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    Flat2 ((planeMatrix u v)ᴴ * C * planeMatrix u v) := by
  intro a b x
  dsimp only
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, ← mulVec_mulVec, planeMatrix_mulVec,
      dotProduct_comm (C *ᵥ _), hC]
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu, hv, huv, hvu, mul_zero, add_zero, zero_add, mul_one]
  ring

private def compressBlock (C : QState) (u v : Fin 3 → ℝ) : Matrix ι ι ℝ :=
  ((planeMatrix u v)ᴴ * C * planeMatrix u v).toBlocks₁₂

private theorem compressBlock_skew_contraction (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    (compressBlock C u v)ᵀ = -compressBlock C u v ∧
      ((1 : Matrix ι ι ℝ) - (compressBlock C u v)ᵀ * compressBlock C u v).PosSemidef := by
  obtain ⟨K, hk, hcontract, hblocks⟩ := (flat_psd_iff_skew_contraction _).mp
    ⟨hC.conjTranspose_mul_mul_same (planeMatrix u v), planeFlat C hf u v hu hv huv⟩
  have h : compressBlock C u v = K := by
    unfold compressBlock
    rw [hblocks]
    rfl
  rw [h]
  exact ⟨hk, hcontract⟩


private def stateBlock (C : QState) (i j : Fin 3) : Matrix ι ι ℝ :=
  C.submatrix (fun a => (i,a)) (fun b => (j,b))

private theorem compression_apply (C : QState) (u v : Fin 3 → ℝ) (a b : ι) :
    compressBlock C u v a b = ∑ i : Fin 3, ∑ j : Fin 3, u i * C (i,a) (j,b) * v j := by
  simp only [compressBlock, Matrix.toBlocks₁₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, planeMatrix, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq', Matrix.of_apply, Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem compression_basis (C : QState) (i j : Fin 3) :
    compressBlock C (Pi.single i 1) (Pi.single j 1) = stateBlock C i j := by
  ext a b
  simp [compression_apply, stateBlock, Pi.single_apply, ite_mul, mul_ite]

private theorem diagonal_stateBlock (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (i : Fin 3) : stateBlock C i i = 1 := by
  let j : Fin 3 := i + 1
  have hij : i ≠ j := by dsimp [j]; fin_cases i <;> decide
  let u : Fin 3 → ℝ := Pi.single i 1
  let v : Fin 3 → ℝ := Pi.single j 1
  obtain ⟨K, _, _, hblocks⟩ := (flat_psd_iff_skew_contraction _).mp
    ⟨hC.conjTranspose_mul_mul_same (planeMatrix u v),
      planeFlat C hf u v (by simp [u]) (by simp [v])
        (by simp [u, v, hij])⟩
  have hd (a b : ι) :
      (((planeMatrix u v)ᴴ * C * planeMatrix u v : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
        (Sum.inl a) (Sum.inl b)) = C (i,a) (i,b) := by
    have h : (((planeMatrix u v)ᴴ * C * planeMatrix u v : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
        (Sum.inl a) (Sum.inl b)) = compressBlock C u u a b := rfl
    rw [h]
    change compressBlock C (Pi.single i 1) (Pi.single i 1) a b = _
    rw [compression_basis]
    rfl
  ext a b
  change C (i,a) (i,b) = (1 : Matrix ι ι ℝ) a b
  rw [← hd a b, hblocks]
  rfl

private theorem swap_stateBlock (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (i j : Fin 3) (hij : i ≠ j) : stateBlock C j i = -stateBlock C i j := by
  obtain ⟨hskew, _⟩ := compressBlock_skew_contraction C hC hf
    (Pi.single i 1) (Pi.single j 1)
    (by simp) (by simp) (by simp [hij])
  rw [compression_basis] at hskew
  rw [← hskew]
  ext a b
  simpa [stateBlock, Matrix.transpose_apply] using hC.isHermitian.apply (i,b) (j,a)

private def directionalBlock (C : QState) (s : Fin 3 → ℝ) : Matrix ι ι ℝ :=
  s 0 • stateBlock C 1 2 + s 1 • stateBlock C 2 0 + s 2 • stateBlock C 0 1

private theorem compression_cross (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (u v : Fin 3 → ℝ) (huv : u ⬝ᵥ v = 0) :
    compressBlock C u v = directionalBlock C (u ⨯₃ v) := by
  have h01 := swap_stateBlock C hC hf 0 1 (by decide)
  have h12 := swap_stateBlock C hC hf 1 2 (by decide)
  have h20 := swap_stateBlock C hC hf 2 0 (by decide)
  ext a b
  have hd (i : Fin 3) : C (i,a) (i,b) = (1 : Matrix ι ι ℝ) a b :=
    congrFun (congrFun (diagonal_stateBlock C hC hf i) a) b
  have hswap (i j : Fin 3) (h : stateBlock C j i = -stateBlock C i j) :
      C (j,a) (i,b) = -C (i,a) (j,b) :=
    congrFun (congrFun h a) b
  have hzero := huv
  rw [dotProduct, Fin.sum_univ_three] at hzero
  have hc0 : (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hc1 : (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hc2 : (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := rfl
  simp only [compression_apply, Fin.sum_univ_three, directionalBlock, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, stateBlock, Matrix.submatrix_apply, hc0, hc1, hc2, hd]
  rw [hswap 0 1 h01, hswap 1 2 h12, hswap 2 0 h20]
  linear_combination (1 : Matrix ι ι ℝ) a b * hzero

private theorem directional_skew_contraction (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (s : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) :
    (directionalBlock C s)ᵀ = -directionalBlock C s ∧
      ((1 : Matrix ι ι ℝ) - (directionalBlock C s)ᵀ * directionalBlock C s).PosSemidef := by
  obtain ⟨u,v,hu,hv,huv,hcross⟩ := frame_for_unit s hs
  rw [← hcross, ← compression_cross C hC hf u v huv]
  exact compressBlock_skew_contraction C hC hf u v hu hv huv



omit [Fintype ι] [DecidableEq ι] in
private theorem directionalBlock_neg (C : QState) (s : Fin 3 → ℝ) :
    directionalBlock C (-s) = -directionalBlock C s := by
  ext a b
  simp [directionalBlock]
  ring

private theorem directionalBlock_skew (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (s : Fin 3 → ℝ) : (directionalBlock C s)ᵀ = -directionalBlock C s := by
  have h (i j : Fin 3) (hij : i ≠ j) : (stateBlock C i j)ᵀ = -stateBlock C i j := by
    have hs := (compressBlock_skew_contraction C hC hf (Pi.single i 1) (Pi.single j 1)
      (by simp) (by simp) (by simp [hij])).1
    simpa only [compression_basis] using hs
  rw [directionalBlock, transpose_add, transpose_add, transpose_smul, transpose_smul,
    transpose_smul, h 1 2 (by decide), h 2 0 (by decide), h 0 1 (by decide)]
  ext a b
  simp
  ring

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "QState" => Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ

private def coefficient (C : QState) : Matrix (Fin 3) (ι × ι) ℝ :=
  fun i ab => ![stateBlock C 1 2 ab.1 ab.2, stateBlock C 2 0 ab.1 ab.2,
    stateBlock C 0 1 ab.1 ab.2] i

omit [Fintype ι] [DecidableEq ι] in
private theorem directionalBlock_apply (C : QState) (s : Fin 3 → ℝ) (a b : ι) :
    directionalBlock C s a b = ((coefficient C)ᵀ *ᵥ s) (a,b) := by
  simp [directionalBlock, coefficient, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

private def deficit (C : QState) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Fintype.card ι : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    coefficient C * (coefficient C)ᵀ

omit [DecidableEq ι] in
private theorem trace_directional_gram (C : QState) (s : Fin 3 → ℝ) :
    let W := (coefficient C)ᵀ *ᵥ s
    ((directionalBlock C s)ᵀ * directionalBlock C s).trace = W ⬝ᵥ W := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    directionalBlock_apply, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
private theorem deficit_quadratic (C : QState) (s : Fin 3 → ℝ) :
    s ⬝ᵥ (deficit C *ᵥ s) =
      (Fintype.card ι : ℝ) * (s ⬝ᵥ s) -
       ((directionalBlock C s)ᵀ * directionalBlock C s).trace := by
  rw [deficit, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← transpose_transpose (coefficient C),
    dotProduct_transpose_mulVec]
  congr 1
  exact (trace_directional_gram C s).symm

private theorem deficit_quadratic_unit (C : QState) (s : Fin 3 → ℝ) (hs : s ⬝ᵥ s = 1) :
    s ⬝ᵥ (deficit C *ᵥ s) =
      ((1 : Matrix ι ι ℝ) - (directionalBlock C s)ᵀ * directionalBlock C s).trace := by
  rw [deficit_quadratic, hs, mul_one, trace_sub, trace_one]

private theorem deficit_posSemidef (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C) :
    (deficit C).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [deficit, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    have hxx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
        (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    let d := Real.sqrt (x ⬝ᵥ x)
    have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hxx)
    let s := d⁻¹ • x
    have hs : s ⬝ᵥ s = 1 := by
      dsimp [s]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← Real.sq_sqrt hxx.le]
      change d⁻¹ * (d⁻¹ * d^2) = 1
      field_simp
    have hcontract := (directional_skew_contraction C hC hf s hs).2
    have htrace := hcontract.trace_nonneg
    rw [← deficit_quadratic_unit C s hs] at htrace
    have eqx : x = d • s := by
      dsimp [s]
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    rw [star_trivial, eqx, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    convert mul_nonneg (sq_nonneg d) htrace using 1
    ring

private theorem odd_trace_deficit (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C)
    (hodd : Odd (Fintype.card ι)) : 3 ≤ (deficit C).trace := by
  have hdiag (i : Fin 3) : 1 ≤ deficit C i i := by
    let s : Fin 3 → ℝ := Pi.single i 1
    have hs : s ⬝ᵥ s = 1 := by simp [s]
    obtain ⟨hskew, hcontract⟩ := directional_skew_contraction C hC hf s hs
    have hr := (skew_trace_defect_lower _ hcontract hskew).1 hodd
    dsimp only at hr
    rw [← Matrix.trace_one (n := ι) (R := ℝ), ← Matrix.trace_sub,
      ← deficit_quadratic_unit C s hs] at hr
    simpa [s, Matrix.mulVec_single_one, Matrix.col_apply] using hr
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  linarith [hdiag 0, hdiag 1, hdiag 2]

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "QState" => Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ

private def energy (B : Matrix ι ι ℝ) : ℝ := ∑ a, ∑ b, B a b * B a b

omit [DecidableEq ι] in
private theorem energy_neg (B : Matrix ι ι ℝ) : energy (-B) = energy B := by
  simp [energy]

private theorem energy_one : energy (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simp [energy, Matrix.one_apply]

omit [DecidableEq ι] in
private theorem trace_square_by_blocks (C : QState) (hC : C.PosSemidef) :
    (C*C).trace = ∑ i, ∑ j, energy (stateBlock C i j) := by
  have hs (p q : Fin 3 × ι) : C q p = C p q := by
    simpa using hC.isHermitian.apply p q
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, energy,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [stateBlock, Matrix.submatrix_apply, hs]

private theorem trace_square_three (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C) :
    (C * C).trace = 3 * (Fintype.card ι : ℝ) +
        2 * (energy (stateBlock C 1 2) + energy (stateBlock C 2 0) +
          energy (stateBlock C 0 1)) := by
  rw [trace_square_by_blocks C hC]
  simp only [Fin.sum_univ_three, diagonal_stateBlock C hC hf, energy_one,
    swap_stateBlock C hC hf 0 1 (by decide), swap_stateBlock C hC hf 1 2 (by decide),
    swap_stateBlock C hC hf 2 0 (by decide), energy_neg]
  ring

omit [DecidableEq ι] in
private theorem energy_direction_basis (C : QState) (i : Fin 3) :
    ((directionalBlock C (Pi.single i 1))ᵀ * directionalBlock C (Pi.single i 1)).trace =
    ![energy (stateBlock C 1 2), energy (stateBlock C 2 0), energy (stateBlock C 0 1)] i := by
  have he (B : Matrix ι ι ℝ) : (Bᵀ * B).trace = energy B := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, energy]
    rw [Finset.sum_comm]
  rw [he]
  fin_cases i <;> simp [directionalBlock]

private theorem trace_square_eq_card_sub_deficit (C : QState) (hC : C.PosSemidef) (hf : FlatRaw C) :
    (C*C).trace = 9 * (Fintype.card ι : ℝ) - 2 * (deficit C).trace := by
  have hdi (i : Fin 3) :
      deficit C i i = (Fintype.card ι : ℝ) -
      ![energy (stateBlock C 1 2), energy (stateBlock C 2 0), energy (stateBlock C 0 1)] i := by
    let s : Fin 3 → ℝ := Pi.single i 1
    have h := deficit_quadratic C s
    simp only [s, Matrix.mulVec_single_one, dotProduct_single_one,
      ← energy_direction_basis] at h ⊢
    simpa using h
  have h0 : deficit C 0 0 = (Fintype.card ι : ℝ) - energy (stateBlock C 1 2) := hdi 0
  have h1 : deficit C 1 1 = (Fintype.card ι : ℝ) - energy (stateBlock C 2 0) := hdi 1
  have h2 : deficit C 2 2 = (Fintype.card ι : ℝ) - energy (stateBlock C 0 1) := hdi 2
  rw [trace_square_three C hC hf]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, h0, h1, h2]
  ring

end

section

private theorem even_odd_half_trace_deficit {m : ℕ} (hm : Odd m)
    (C : Matrix (Fin 3 × Fin (2*m)) (Fin 3 × Fin (2*m)) ℝ)
    (hC : C.PosSemidef) (hf : FlatRaw C) :
    4 ≤ (deficit C).trace := by
  let K := directionalBlock C
  have hcont (i j : Fin (2*m)) : Continuous (fun s => K s i j) := by
    simp only [K, directionalBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  obtain ⟨f, hfcont, hfodd, hfzero⟩ := exists_continuous_odd_of_skewFamily hm K hcont
    (directionalBlock_neg C) (directionalBlock_skew C hC hf)
  have heven : Even (Fintype.card (Fin (2*m))) := by
    rw [Fintype.card_fin]
    exact ⟨m, two_mul m⟩
  have h := two_mul_le_trace_of_signed_zeros (deficit_posSemidef C hC hf)
    2 f hfcont hfodd fun s hs hfs => by
      obtain ⟨hsw, hc⟩ := directional_skew_contraction C hC hf s hs
      rw [deficit_quadratic_unit C s hs, Matrix.trace_sub, Matrix.trace_one]
      exact (skew_trace_defect_lower _ hc hsw).2 heven (hfzero s hfs)
  linarith

end

section

def purityDeficit (n : ℕ) : ℝ :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 8 else 6

private theorem raw_purity_upper (n : ℕ) (C : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℝ)
    (hC : C.PosSemidef) (hf : FlatRaw C) :
    (C*C).trace ≤ 9 * (n : ℝ) - purityDeficit n := by
  rw [trace_square_eq_card_sub_deficit C hC hf, Fintype.card_fin]
  by_cases h0 : n % 4 = 0
  · have h := (deficit_posSemidef C hC hf).trace_nonneg
    simp only [purityDeficit, h0, ite_true]
    linarith
  · by_cases h2 : n % 4 = 2
    · norm_num [purityDeficit, h2]
      have hd : 4 ≤ (deficit C).trace := by
        have he : n = 2 * (n / 2) := by omega
        have hm : Odd (n / 2) := ⟨n / 4, by omega⟩
        generalize n / 2 = m at he hm
        subst n
        exact even_odd_half_trace_deficit hm C hC hf
      linarith
    · have hn : Odd n := ⟨n / 2, by omega⟩
      have hd := odd_trace_deficit C hC hf
      simp only [Fintype.card_fin] at hd
      specialize hd hn
      simp only [purityDeficit, h0, h2, ite_false]
      linarith

end

section

abbrev State (n : ℕ) := Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℝ

def FlatNormalized {n : ℕ} (C : State n) : Prop :=
  ∀ (u : Fin 3 → ℝ) (v : Fin n → ℝ), let w := productVector u v
    w ⬝ᵥ (C *ᵥ w) = (3 * (n : ℝ))⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))

private theorem residual_formula (n : ℕ) :
    (36 : ℝ) * ((n / 4 : ℕ) : ℝ) + residualPurity (n % 4) =
      9 * (n : ℝ) - purityDeficit n := by
  have hn := Nat.mod_add_div n 4
  have hc : ((n % 4 : ℕ) : ℝ) + 4 * ((n / 4 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hn
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0|h1|h2|h3
  all_goals
    simp_all [residualPurity, purityDeficit]
    linarith

private theorem normalized_upper (n : ℕ) (hn : 0 < n) (ρ : State n)
    (hp : ρ.PosSemidef) (hf : FlatNormalized ρ) :
    ρ.trace = 1 ∧
    (ρ*ρ).trace ≤ (9 * (n : ℝ) - purityDeficit n) / (3 * (n : ℝ))^2 := by
  let d := 3 * (n : ℝ)
  have hd : 0 < d := by positivity
  let C := d • ρ
  have hC : C.PosSemidef := hp.smul hd.le
  have hF : FlatRaw C := by
    intro u v
    have h := hf u v
    dsimp only at h
    change (productVector u v) ⬝ᵥ (C *ᵥ productVector u v) = _
    dsimp only [C]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h]
    change d * (d⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have ht : C.trace = d := by simpa [d] using flatRaw_trace C hF
  refine ⟨?_, ?_⟩
  · change (d • ρ).trace = d at ht
    rw [Matrix.trace_smul, smul_eq_mul] at ht
    exact (mul_right_inj' hd.ne').mp (ht.trans (mul_one d).symm)
  have h := raw_purity_upper n C hC hF
  dsimp only [C] at h
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul] at h
  apply (le_div_iff₀ (by positivity : 0 < (3 * (n : ℝ))^2)).2
  calc
    (ρ * ρ).trace * (3 * (n : ℝ))^2 = (d*d) * (ρ*ρ).trace := by dsimp [d]; ring
    _ ≤ _ := h

theorem sharp_normalized_purity (n : ℕ) (hn : 0 < n) :
    let readout := fun ρ : State n => (ρ*ρ).trace
    (∀ ρ : State n, ρ.PosSemidef → FlatNormalized ρ →
      ρ.trace = 1 ∧
      readout ρ ≤ (9 * (n : ℝ) - purityDeficit n) / (3 * (n : ℝ))^2) ∧
    ∃ ρ : State n, ρ.PosSemidef ∧ ρ.trace = 1 ∧ FlatNormalized ρ ∧
      readout ρ = (9 * (n : ℝ) - purityDeficit n) / (3 * (n : ℝ))^2 := by
  dsimp only
  refine ⟨normalized_upper n hn, ?_⟩
  obtain ⟨ρ, hp, ht, hf, he⟩ := normalized_all_size_attainment n hn
  rw [residual_formula n] at he
  exact ⟨ρ, hp, ht, hf, he⟩

end

end D5.S3.Quantum.Information.GramGeometry.QutritByNPurity
