/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveRankAtPrefixEquality
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The largest rank at leading-five equality for real product-bounded five-by-five Grams. -/

import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix
import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import D5.S3.Quantum.Foundation.FlatRealCompositionGram

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.RawRank

open Matrix
open D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds (det_skew_odd)
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open scoped Matrix Kronecker

noncomputable section

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The complex structure in the ordered frame `(e₁, e₂, Je₁, Je₂)`. -/
private def standardJ : Mat4 :=
  !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

private theorem standardJ_transpose : standardJᵀ = -standardJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [standardJ]

private theorem standardJ_sq : standardJ * standardJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private def ofPair (p : ℝ × ℝ) : Mat4 :=
  !![0, p.1, 0, p.2; -p.1, 0, -p.2, 0;
     0, p.2, 0, -p.1; -p.2, 0, p.1, 0]

private theorem ofPair_entries {A : Mat4} (hskew : Aᵀ = -A)
    (hanti : A * standardJ = -(standardJ * A)) :
    ofPair (A 0 1, A 0 3) = A := by
  have hs (i j : Fin 4) : A j i = -A i j :=
    congrArg (fun B : Mat4 => B i j) hskew
  have ha (i j : Fin 4) := congrArg (fun B : Mat4 => B i j) hanti
  have h02 : A 0 2 = 0 := by
    have h := ha 0 0
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 0 2]
  have h13 : A 1 3 = 0 := by
    have h := ha 1 1
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 1 3]
  have h12 : A 1 2 = -A 0 3 := by
    have h := ha 0 1
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h, hs 1 2]
  have h23 : A 2 3 = -A 0 1 := by
    have h := ha 0 3
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] at h
    linarith only [h]
  have hdiag (i : Fin 4) : A i i = 0 := by linarith only [hs i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofPair, hdiag, h02, h13, h12, h23, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

private abbrev Index := Fin 4 ⊕ Unit
private abbrev Mat5 := Matrix Index Index ℝ
private abbrev Vec5 := Index → ℝ

/-- The second saturated slice. Its last coordinate is the kernel. -/
private def secondAnchor : Mat5 := fromBlocks standardJ 0 0 0

/-- Matrix coefficient on a pair of local vectors. -/
private def pairing {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ y)

/-- The homogeneous raw cap for the two aligned anchors and all other slices. -/
private def ProductCap {α : Type*} [Fintype α] (tail : α → Mat5) : Prop :=
  ∀ x y : Vec5,
    pairing 1 x y ^ 2 + pairing secondAnchor x y ^ 2 + ∑ i, pairing (tail i) x y ^ 2
      ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)

private theorem skew_of_diagonal_pairing_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ x, pairing A x x = 0) : Aᵀ = -A := by
  have hcross (x y : ι → ℝ) : pairing A x y + pairing A y x = 0 := by
    have hxy := h (x + y)
    unfold pairing at *
    simpa only [mulVec_add, add_dotProduct, dotProduct_add, h, zero_add, add_zero,
      add_comm] using hxy
  ext i j
  have hentry := hcross (Pi.single j 1) (Pi.single i 1)
  change A j i = -A i j
  apply add_eq_zero_iff_eq_neg.mp
  simpa [pairing, mulVec_single, single_dotProduct] using hentry

private theorem tail_sq_le_sum {α : Type*} [Fintype α] (tail : α → Mat5)
    (i : α) (x y : Vec5) :
    pairing (tail i) x y ^ 2 ≤ ∑ j, pairing (tail j) x y ^ 2 := by
  classical
  exact Finset.single_le_sum (fun j _ => sq_nonneg (pairing (tail j) x y))
    (Finset.mem_univ i)

private def extend (u : Fin 4 → ℝ) : Vec5 := Sum.elim u 0

private theorem extend_dot (u v : Fin 4 → ℝ) : extend u ⬝ᵥ extend v = u ⬝ᵥ v := by
  simp [extend, dotProduct, Fintype.sum_sum_type]

private theorem anchor_extend (u : Fin 4 → ℝ) :
    secondAnchor *ᵥ extend u = extend (standardJ *ᵥ u) := by
  rw [secondAnchor, fromBlocks_mulVec]
  ext (i | i) <;> simp [extend]

private theorem standardJ_dot (u : Fin 4 → ℝ) :
    (standardJ *ᵥ u) ⬝ᵥ (standardJ *ᵥ u) = u ⬝ᵥ u := by
  have hJ : standardJᵀ * standardJ = 1 := by
    rw [standardJ_transpose, neg_mul, standardJ_sq, neg_neg]
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hJ, one_mulVec]

private theorem pairing_extend (A : Mat5) (u v : Fin 4 → ℝ) :
    pairing A (extend u) (extend v) = pairing (A.submatrix Sum.inl Sum.inl) u v := by
  simp [pairing, extend, mulVec, dotProduct, Fintype.sum_sum_type]

/-- The raw product cap itself forces each tail slice to be skew and its retained
block to anticommute with the orthogonal skew anchor. -/
private theorem tail_skew_and_anticommutes {α : Type*} [Fintype α] (tail : α → Mat5)
    (hcap : ProductCap tail) (i : α) :
    (tail i)ᵀ = -(tail i) ∧
      let B := (tail i).submatrix Sum.inl Sum.inl
      B * standardJ = -(standardJ * B) := by
  have hskew : (tail i)ᵀ = -(tail i) := by
    apply skew_of_diagonal_pairing_zero
    intro x
    have h := hcap x x
    have hId : pairing (1 : Mat5) x x = x ⬝ᵥ x := by simp [pairing]
    rw [hId] at h
    nlinarith only [h, tail_sq_le_sum tail i x x, sq_nonneg (pairing secondAnchor x x)]
  let B := (tail i).submatrix Sum.inl Sum.inl
  have hBt : Bᵀ = -B := by
    dsimp only [B]
    rw [transpose_submatrix, hskew]
    rfl
  have hdiag (u : Fin 4 → ℝ) : pairing (standardJᵀ * B) u u = 0 := by
    let x := extend (standardJ *ᵥ u)
    let y := extend u
    have hnorm : x ⬝ᵥ x = y ⬝ᵥ y := by
      dsimp only [x, y]
      rw [extend_dot, extend_dot, standardJ_dot]
    have hK : pairing secondAnchor x y = y ⬝ᵥ y := by
      change x ⬝ᵥ (secondAnchor *ᵥ extend u) = y ⬝ᵥ y
      rw [anchor_extend]
      exact hnorm
    have h := hcap x y
    rw [hK, hnorm] at h
    have hz : pairing (tail i) x y = 0 := by
      nlinarith only [h, tail_sq_le_sum tail i x y, sq_nonneg (pairing (1 : Mat5) x y)]
    unfold pairing
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
    exact (pairing_extend (tail i) (standardJ *ᵥ u) u).symm.trans hz
  have hs := skew_of_diagonal_pairing_zero _ hdiag
  refine ⟨hskew, ?_⟩
  change B * standardJ = -(standardJ * B)
  rw [transpose_mul, transpose_transpose, hBt, standardJ_transpose] at hs
  simpa only [neg_mul, neg_neg] using congrArg (fun C : Mat4 => -C) hs

private abbrev TailCoordinates := (ℝ × ℝ) × (Fin 4 → ℝ)

/-- Extend an anticommuting skew block by one skew row and column. -/
private def fromTailCoordinates : TailCoordinates →ₗ[ℝ] Mat5 where
  toFun p := fromBlocks (ofPair p.1) (of fun i _ => p.2 i) (of fun _ j => -p.2 j) 0
  map_add' p q := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp [ofPair, add_comm]
  map_smul' r p := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp [ofPair, mul_neg]

private theorem exists_tail_coordinates (A : Mat5) (hA : Aᵀ = -A)
    (hB : let B := A.submatrix Sum.inl Sum.inl
      B * standardJ = -(standardJ * B)) :
    ∃ p, fromTailCoordinates p = A := by
  let B := A.submatrix Sum.inl Sum.inl
  have hBt : Bᵀ = -B := by
    dsimp only [B]
    rw [transpose_submatrix, hA]
    rfl
  refine ⟨((B 0 1, B 0 3), fun i => A (.inl i) (.inr ())), ?_⟩
  have hs (i j : Index) : A j i = -A i j :=
    congrArg (fun M : Mat5 => M i j) hA
  ext (i | ⟨⟩) (j | ⟨⟩)
  · exact congrArg (fun C : Mat4 => C i j) (ofPair_entries hBt hB)
  · rfl
  · exact (hs (.inl j) (.inr ())).symm
  · change 0 = A (.inr ()) (.inr ())
    linarith only [hs (.inr ()) (.inr ())]

private abbrev Mode := Index × Index

/-- Row-major coordinates, so the first tensor factor matches the left local vector. -/
private def rowMajor : Mat5 →ₗ[ℝ] (Mode → ℝ) where
  toFun A := Aᵀ.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The row factor whose first two slices are the saturated anchors. -/
private def modeFactor {α : Type*} (tail : α → Mat5) : Matrix (Option (Option α)) Mode ℝ :=
  of (fun i => rowMajor (i.elim 1 (fun j => j.elim secondAnchor tail)))

private def fullCoordinates : (ℝ × ℝ × TailCoordinates) →ₗ[ℝ] (Mode → ℝ) where
  toFun p := rowMajor (p.1 • 1 + p.2.1 • secondAnchor + fromTailCoordinates p.2.2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, add_add_add_comm]
  map_smul' c p := by
    simp [smul_smul, smul_add]

/-- The full Gram of an aligned product-capped pencil has rank at most eight,
including when its slices are linearly dependent. -/
private theorem gram_rank_le_eight {α : Type*} [Fintype α] (tail : α → Mat5)
    (hcap : ProductCap tail) : ((modeFactor tail)ᵀ * modeFactor tail).rank ≤ 8 := by
  rw [rank_transpose_mul_self, rank_eq_finrank_span_row]
  have hle : Submodule.span ℝ (Set.range (modeFactor tail).row) ≤ fullCoordinates.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      exact ⟨(1, 0, 0), by simp [fullCoordinates, modeFactor, Matrix.row]; rfl⟩
    | some i =>
      cases i with
      | none =>
        exact ⟨(0, 1, 0), by simp [fullCoordinates, modeFactor, Matrix.row]; rfl⟩
      | some i =>
        obtain ⟨hskew, hanti⟩ := tail_skew_and_anticommutes tail hcap i
        obtain ⟨p, hp⟩ := exists_tail_coordinates (tail i) hskew hanti
        exact ⟨(0, 0, p), by simp [fullCoordinates, modeFactor, Matrix.row, hp]; rfl⟩
  refine (Submodule.finrank_mono hle).trans (fullCoordinates.finrank_range_le.trans_eq ?_)
  simp [Module.finrank_prod]

private abbrev V := EuclideanSpace ℝ Index

private def energy (A : Mat5) : ℝ := (Aᵀ * A).trace

private def Contractive (A : Mat5) : Prop :=
  ∀ y : Vec5, (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ y

private def PencilCap {ι : Type*} [Fintype ι] (A : ι → Mat5) : Prop :=
  ∀ x y : Vec5, ∑ i, pairing (A i) x y ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)

private def factor {ι : Type*} (A : ι → Mat5) : Matrix ι Mode ℝ :=
  of fun i => rowMajor (A i)

private theorem dot_self_nonneg (x : Vec5) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem slice_contractive {ι : Type*} [Fintype ι] {A : ι → Mat5}
    (h : PencilCap A) (i : ι) : Contractive (A i) := by
  intro y
  let x := A i *ᵥ y
  have hle := Finset.single_le_sum (f := fun j => pairing (A j) x y ^ 2)
    (fun j _ => sq_nonneg (pairing (A j) x y)) (Finset.mem_univ i)
  have hs := hle.trans (h x y)
  change (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) at hs
  rcases (dot_self_nonneg x).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (dot_self_nonneg y)
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hs) hp

private theorem psd_deficit {A : Mat5} (h : Contractive A) :
    (1 - Aᵀ * A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_one.sub (by simpa using isHermitian_conjTranspose_mul_self A)
  · intro y
    simpa only [Pi.star_apply, star_trivial, star_trivial, sub_mulVec, one_mulVec,
      dotProduct_sub, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm] using
      sub_nonneg.mpr (h y)

private theorem top_unit {A : Mat5} (hc : Contractive A) (he : energy A = 5) :
    Aᵀ * A = 1 := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (psd_deficit hc).trace_eq_zero_iff.mp
  rw [trace_sub, trace_one, ← energy, he]
  norm_num [Fintype.card_sum]

private theorem skew_of_identity_slice {ι : Type*} [Fintype ι] {A : ι → Mat5}
    (h : PencilCap A) {top i : ι} (hi : i ≠ top) (htop : A top = 1) :
    (A i)ᵀ = -(A i) := by
  classical
  apply skew_of_diagonal_pairing_zero
  intro x
  have hall := h x x
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top), htop] at hall
  have hi' : i ∈ (Finset.univ : Finset ι).erase top := Finset.mem_erase.mpr
    ⟨hi, Finset.mem_univ i⟩
  have hs := Finset.single_le_sum (f := fun j => pairing (A j) x x ^ 2)
    (fun j _ => sq_nonneg (pairing (A j) x x)) hi'
  simp only [pairing, one_mulVec] at hall hs ⊢
  nlinarith

private theorem energy_sum (A : Mat5) : energy A = ∑ j, ∑ i, A i j ^ 2 := by
  simp [energy, trace, Matrix.mul_apply, pow_two]

private theorem rowMajor_product (A : Mat5) (x y : Vec5) :
    rowMajor A ⬝ᵥ productVector x y = pairing A x y := by
  rw [pairing, dot_mulVec_eq_sum_sum, Finset.sum_comm]
  simp only [dotProduct, productVector, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change A i j * (x i * y j) = x i * A i j * y j
  ring

private theorem factor_reading {ι : Type*} [Fintype ι] (A : ι → Mat5) (x y : Vec5) :
    let z := productVector x y
    z ⬝ᵥ (((factor A)ᵀ * factor A) *ᵥ z) = ∑ i, pairing (A i) x y ^ 2 := by
  dsimp only
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  have hentry (i : ι) : (factor A *ᵥ productVector x y) i = pairing (A i) x y :=
    rowMajor_product _ _ _
  simp only [dotProduct, hentry, pow_two]

private theorem inner_dot (x y : V) : inner ℝ x y = (⇑x) ⬝ᵥ (⇑y) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private def columns (b : OrthonormalBasis Index ℝ V) : Mat5 :=
  (EuclideanSpace.basisFun Index ℝ).toBasis.toMatrix b.toBasis

@[simp] private theorem columns_apply (b : OrthonormalBasis Index ℝ V) (i j : Index) :
    columns b i j = b j i := rfl

private theorem columns_orthogonal (b : OrthonormalBasis Index ℝ V) :
    (columns b)ᵀ * columns b = 1 := by
  simpa [columns] using
    (EuclideanSpace.basisFun Index ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b

private theorem skew_dot {K : Mat5} (hs : Kᵀ = -K) (x y : Vec5) :
    (K *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (K *ᵥ y)) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hs, neg_mulVec, dotProduct_neg]

private theorem skew_diag {K : Mat5} (hs : Kᵀ = -K) (x : Vec5) :
    x ⬝ᵥ (K *ᵥ x) = 0 := by
  have h := skew_dot hs x x
  rw [dotProduct_comm (K *ᵥ x) x] at h
  linarith

private theorem skew_kernel {K : Mat5} (hs : Kᵀ = -K) :
    ∃ k : Vec5, k ⬝ᵥ k = 1 ∧ K *ᵥ k = 0 := by
  have hd := det_skew_odd K hs (by decide)
  obtain ⟨v, hv, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let w : V := WithLp.toLp 2 v
  have hw : w ≠ 0 := by simpa [w] using hv
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hvv : v ⬝ᵥ v = ‖w‖ ^ 2 := by
    simpa only [inner_dot] using (real_inner_self_eq_norm_sq w)
  refine ⟨‖w‖⁻¹ • v, ?_, by rw [mulVec_smul, hKv, smul_zero]⟩
  rw [smul_dotProduct, dotProduct_smul, hvv]
  simp only [smul_eq_mul]
  field_simp

private theorem skew_deficit {K : Mat5} (hc : Contractive K) (he : energy K = 4)
    {k : Vec5} (hk : k ⬝ᵥ k = 1) (hKk : K *ᵥ k = 0) :
    1 - Kᵀ * K = vecMulVec k k := by
  let D := 1 - Kᵀ * K - vecMulVec k k
  have hD : D.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply (psd_deficit hc).isHermitian.sub
      apply IsHermitian.ext
      intro i j
      simp [vecMulVec_apply, mul_comm]
    · intro x
      have h := hc (x - (k ⬝ᵥ x) • k)
      rw [mulVec_sub, mulVec_smul, hKk, smul_zero, sub_zero] at h
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        hk, dotProduct_comm x k, smul_eq_mul] at h
      simp only [D, star_trivial, sub_mulVec, one_mulVec, dotProduct_sub,
        ← mulVec_mulVec, dotProduct_transpose_mulVec, vecMulVec_mulVec, dotProduct_smul,
        dotProduct_comm x k]
      change 0 ≤ x ⬝ᵥ x - (K *ᵥ x) ⬝ᵥ (K *ᵥ x) - (k ⬝ᵥ x) * (k ⬝ᵥ x)
      linarith
  have htrace : D.trace = 0 := by
    have hb : (vecMulVec k k).trace = 1 := hk
    dsimp only [D]
    rw [trace_sub, trace_sub, trace_one, ← energy, he, hb]
    norm_num [Fintype.card_sum]
  exact sub_eq_zero.mp (hD.trace_eq_zero_iff.mp htrace)

private theorem skew_gram_on_perp {K : Mat5} {k x y : Vec5}
    (h : 1 - Kᵀ * K = vecMulVec k k) (hy : k ⬝ᵥ y = 0) :
    (K *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ y := by
  have hh := congrArg (fun A : Mat5 => A *ᵥ y) h
  simp only [sub_mulVec, one_mulVec, vecMulVec_mulVec, hy, MulOpposite.op_zero, zero_smul, ← mulVec_mulVec] at hh
  calc
    (K *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ (Kᵀ *ᵥ (K *ᵥ y)) := by
      rw [dotProduct_transpose_mulVec K x (K *ᵥ y), dotProduct_comm]
    _ = x ⬝ᵥ y := congrArg (fun z : Vec5 => x ⬝ᵥ z) (sub_eq_zero.mp hh).symm

private theorem skew_sq_on_perp {K : Mat5} {k y : Vec5} (hs : Kᵀ = -K)
    (h : 1 - Kᵀ * K = vecMulVec k k) (hy : k ⬝ᵥ y = 0) :
    K *ᵥ (K *ᵥ y) = -y := by
  have hh := congrArg (fun A : Mat5 => A *ᵥ y) h
  simp only [sub_mulVec, one_mulVec, vecMulVec_mulVec, hy, MulOpposite.op_zero, zero_smul, ← mulVec_mulVec,
    hs, neg_mulVec] at hh
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hh).symm

private def frame (u w ku kw k : Vec5) (i : Index) : V :=
  WithLp.toLp 2 (Sum.elim ![u, w, ku, kw] (fun _ => k) i)

private theorem finrank_V : Module.finrank ℝ V = Fintype.card Index := finrank_euclideanSpace

set_option linter.unusedSimpArgs false in
/-- Construct the moving frame in the order (u,w,Ku,Kw,k). -/
private theorem skew_pivot {K : Mat5} (hs : Kᵀ = -K) (hc : Contractive K)
    (he : energy K = 4) :
    ∃ b : OrthonormalBasis Index ℝ V,
      (columns b)ᵀ * K * columns b = secondAnchor := by
  classical
  obtain ⟨k, hk, hKk⟩ := skew_kernel hs
  have hd := skew_deficit hc he hk hKk
  let kV : V := WithLp.toLp 2 k
  obtain ⟨start, hstart⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_V (v := fun _ => kV) (s := {Sum.inr ()}) (by
      rw [orthonormal_iff_ite]
      intro i j
      have hij : i = j := Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
        (Set.mem_singleton_iff.mp j.property).symm)
      simp only [hij, ite_true]
      rw [inner_dot]
      exact hk)
  have hstartK : start (.inr ()) = kV := hstart _ (Set.mem_singleton _)
  let u : Vec5 := ⇑(start (.inl 0))
  have hu : u ⬝ᵥ u = 1 := by
    simpa only [inner_dot, u, ite_true] using
      (orthonormal_iff_ite.mp start.orthonormal (.inl 0) (.inl 0))
  have hku : k ⬝ᵥ u = 0 := by
    simpa [hstartK, inner_dot, kV, u] using
      (orthonormal_iff_ite.mp start.orthonormal (.inr ()) (.inl 0))
  let ku := K *ᵥ u
  have hKu : ku ⬝ᵥ ku = 1 := (skew_gram_on_perp hd hku).trans hu
  have huKu : u ⬝ᵥ ku = 0 := skew_diag hs u
  have hkKu : k ⬝ᵥ ku = 0 := by
    have h := skew_dot hs k u
    rw [hKk, zero_dotProduct] at h
    exact (neg_eq_zero.mp h.symm)
  let s : Set Index := {Sum.inl 0, Sum.inl 2, Sum.inr ()}
  obtain ⟨mid, hmid⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_V (v := frame u 0 ku 0 k) (s := s) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      simp only [Subtype.ext_iff, Set.domRestrict, inner_dot]
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      all_goals norm_num [frame, hu, hk, hKu, hku, huKu, hkKu]
      all_goals exact (dotProduct_comm _ _).trans (by assumption))
  have hmidu : mid (.inl 0) = WithLp.toLp 2 u := hmid _ (by simp [s])
  have hmidKu : mid (.inl 2) = WithLp.toLp 2 ku := hmid _ (by simp [s])
  have hmidk : mid (.inr ()) = kV := hmid _ (by simp [s])
  let w : Vec5 := ⇑(mid (.inl 1))
  have hw : w ⬝ᵥ w = 1 := by
    simpa only [inner_dot, w, ite_true] using
      (orthonormal_iff_ite.mp mid.orthonormal (.inl 1) (.inl 1))
  have huw : u ⬝ᵥ w = 0 := by
    simpa [hmidu, inner_dot, w] using
      (orthonormal_iff_ite.mp mid.orthonormal (.inl 0) (.inl 1))
  have hKuw : ku ⬝ᵥ w = 0 := by
    simpa [hmidKu, inner_dot, w] using
      (orthonormal_iff_ite.mp mid.orthonormal (.inl 2) (.inl 1))
  have hkw : k ⬝ᵥ w = 0 := by
    simpa [hmidk, inner_dot, kV, w] using
      (orthonormal_iff_ite.mp mid.orthonormal (.inr ()) (.inl 1))
  let kw := K *ᵥ w
  have hKw : kw ⬝ᵥ kw = 1 := (skew_gram_on_perp hd hkw).trans hw
  have hwKw : w ⬝ᵥ kw = 0 := skew_diag hs w
  have huKw : u ⬝ᵥ kw = 0 := by
    have h := skew_dot hs u w
    change ku ⬝ᵥ w = -(u ⬝ᵥ kw) at h
    linarith
  have hkKw : k ⬝ᵥ kw = 0 := by
    have h := skew_dot hs k w
    rw [hKk, zero_dotProduct] at h
    exact neg_eq_zero.mp h.symm
  have hKuKw : ku ⬝ᵥ kw = 0 := (skew_gram_on_perp hd hkw).trans huw
  have hon : Orthonormal ℝ (frame u w ku kw k) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_dot]
    rcases i with i | ⟨⟩
    all_goals rcases j with j | ⟨⟩
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals norm_num [frame]
    all_goals first | assumption | rw [dotProduct_comm]; assumption
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_V (v := frame u w ku kw k) (s := Set.univ) (by
      exact hon.comp (fun i : (Set.univ : Set Index) => i.val) Subtype.val_injective)
  have hb' (i : Index) : b i = frame u w ku kw k i := hb _ (Set.mem_univ _)
  have hKu' : K *ᵥ ku = -u := skew_sq_on_perp hs hd hku
  have hKw' : K *ᵥ kw = -w := skew_sq_on_perp hs hd hkw
  have hcoeff (i j : Index) : ((columns b)ᵀ * K * columns b) i j =
      (⇑(b i)) ⬝ᵥ (K *ᵥ ⇑(b j)) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, mulVec, dotProduct]
  refine ⟨b, ?_⟩
  ext i j
  have eku : K *ᵥ u = ku := rfl
  have ekw : K *ᵥ w = kw := rfl
  rw [hcoeff, hb' i, hb' j]
  rcases i with i | ⟨⟩
  all_goals rcases j with j | ⟨⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [secondAnchor, standardJ, frame, eku, ekw,
    hKu', hKw', hKk, dotProduct_neg, hu, hw, hk, hKu, hKw, hku, hkw, huKu, hkKu,
    huw, hKuw, hwKw, huKw, hkKw, hKuKw]
  all_goals rw [dotProduct_comm]
  all_goals simp [huKu, huKw, hwKw, hkKu, hkKw, hKuKw, huw, hKuw, hku, hkw]

private def rotate (L R A : Mat5) : Mat5 := Lᵀ * A * R

private theorem rotate_pairing (L R A : Mat5) (x y : Vec5) :
    pairing (rotate L R A) x y = pairing A (L *ᵥ x) (R *ᵥ y) := by
  unfold pairing rotate
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

private theorem rotate_cap {ι : Type*} [Fintype ι] {A : ι → Mat5} (h : PencilCap A)
    {L R : Mat5} (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    PencilCap (fun i => rotate L R (A i)) := by
  intro x y
  have hnorm (Q : Mat5) (hQ : Qᵀ * Q = 1) (v : Vec5) :
      (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hQ, one_mulVec]
  simpa only [rotate_pairing, hnorm L hL, hnorm R hR] using h (L *ᵥ x) (R *ᵥ y)

private theorem energy_rotate_left {L : Mat5} (hL : Lᵀ * L = 1) (A : Mat5) :
    energy (Lᵀ * A) = energy A := by
  have hL' := mul_eq_one_comm.mp hL
  unfold energy
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc L Lᵀ, hL', one_mul]

private theorem factor_rotate {ι : Type*} (A : ι → Mat5) (L R : Mat5) :
    factor (fun i => rotate L R (A i)) = factor A * (L ⊗ₖ R) := by
  ext i ⟨u,v⟩
  change (Lᵀ * A i * R) u v = (factor A * (L ⊗ₖ R)) i (u,v)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change L a u * A i a b * R b v = A i a b * (L a u * R b v)
  ring

private theorem factor_rank_rotate {ι : Type*} [Fintype ι] (A : ι → Mat5)
    {L R : Mat5} (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) :
    (factor (fun i => rotate L R (A i))).rank = (factor A).rank := by
  let T : Matrix Mode Mode ℝ := L ⊗ₖ R
  let S : Matrix Mode Mode ℝ := Lᵀ ⊗ₖ Rᵀ
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [← mul_kronecker_mul, hL, hR, one_kronecker_one]
  have hTS := mul_eq_one_comm.mp hST
  rw [factor_rotate]
  change (factor A * T).rank = (factor A).rank
  apply le_antisymm (rank_mul_le_left _ _)
  calc
    (factor A).rank = (factor A * T * S).rank := by rw [Matrix.mul_assoc, hTS, Matrix.mul_one]
    _ ≤ (factor A * T).rank := rank_mul_le_left _ _

/-- Move the full factor into the anchor coordinates using one orthogonal matrix per local axis. -/
private theorem exists_aligned_factor {α : Type*} [Fintype α]
    (A : Option (Option α) → Mat5) (h : PencilCap A)
    (h₁ : energy (A none) = 5) (h₂ : energy (A (some none)) = 4) :
    ∃ (L R : Mat5) (tail : α → Mat5),
      Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧
      factor A * (L ⊗ₖ R) = modeFactor tail ∧ ProductCap tail := by
  classical
  let U := A none
  have hU : Uᵀ * U = 1 := top_unit (slice_contractive h none) h₁
  let B := fun i => rotate U 1 (A i)
  have hB : PencilCap B := rotate_cap h hU (by simp)
  have hB₁ : B none = 1 := by simpa [B, rotate, U] using hU
  have hB₂ : energy (B (some none)) = 4 := by
    simpa [B, rotate, energy_rotate_left hU] using h₂
  let K := B (some none)
  have hK : Kᵀ = -K := skew_of_identity_slice hB (by simp) hB₁
  obtain ⟨b, hb⟩ := skew_pivot hK (slice_contractive hB (some none)) hB₂
  let Q := columns b
  have hQ : Qᵀ * Q = 1 := columns_orthogonal b
  let C := fun i => rotate Q Q (B i)
  have hC : PencilCap C := rotate_cap hB hQ hQ
  have hC₁ : C none = 1 := by simpa [C, rotate, hB₁] using hQ
  have hC₂ : C (some none) = secondAnchor := hb
  let tail := fun i : α => C (some (some i))
  have htail : ProductCap tail := by
    intro x y
    simpa only [Fintype.sum_option, hC₁, hC₂, tail, add_assoc, add_left_comm, add_comm] using hC x y
  have hf : factor C = modeFactor tail := by
    ext i j
    cases i with
    | none => exact congrArg (fun D : Mat5 => rowMajor D j) hC₁
    | some i =>
      cases i with
      | none => exact congrArg (fun D : Mat5 => rowMajor D j) hC₂
      | some i => rfl
  have hL : (U * Q)ᵀ * (U * Q) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Uᵀ, hU,
      Matrix.one_mul, hQ]
  have hC' (i : Option (Option α)) : C i = rotate (U * Q) Q (A i) := by
    simp only [C, B, rotate, Matrix.mul_one, transpose_mul, Matrix.mul_assoc]
  refine ⟨U * Q, Q, tail, hL, hQ, ?_, htail⟩
  rw [← factor_rotate A]
  exact (congrArg factor (funext hC')).symm.trans hf

/-- Apply the aligned rank bound to the full orthogonally moved factor. -/
private theorem rank_le_eight_of_factor {α : Type*} [Fintype α]
    (A : Option (Option α) → Mat5) (h : PencilCap A)
    (h₁ : energy (A none) = 5) (h₂ : energy (A (some none)) = 4) :
    ((factor A)ᵀ * factor A).rank ≤ 8 := by
  obtain ⟨L, R, tail, hL, hR, hf, htail⟩ := exists_aligned_factor A h h₁ h₂
  have hr := factor_rank_rotate A hL hR
  rw [factor_rotate, hf] at hr
  rw [rank_transpose_mul_self, ← hr, ← rank_transpose_mul_self]
  exact gram_rank_le_eight tail htail

variable {n : Type*} [Fintype n] [DecidableEq n]

private def spectralFactor {G : Matrix n n ℝ} (hG : G.PosSemidef) : Matrix n n ℝ :=
  diagonal (fun i => Real.sqrt (hG.isHermitian.eigenvalues i)) *
    (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ

private theorem spectralFactor_apply {G : Matrix n n ℝ} (hG : G.PosSemidef) (i j : n) :
    spectralFactor hG i j =
      Real.sqrt (hG.isHermitian.eigenvalues i) * hG.isHermitian.eigenvectorBasis i j := by
  rw [spectralFactor, diagonal_mul, transpose_apply, IsHermitian.eigenvectorUnitary_apply]

private theorem spectralFactor_gram {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    (spectralFactor hG)ᵀ * spectralFactor hG = G := by
  symm
  conv_lhs => rw [hG.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [spectralFactor, transpose_mul, diagonal_transpose, transpose_transpose,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  have hd : diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues) =
      diagonal (fun i => Real.sqrt (hG.isHermitian.eigenvalues i) *
        Real.sqrt (hG.isHermitian.eigenvalues i)) := by
    congr 1
    funext i
    exact (Real.mul_self_sqrt (hG.eigenvalues_nonneg i)).symm
  rw [hd]

private theorem spectralFactor_row_energy {G : Matrix n n ℝ}
    (hG : G.PosSemidef) (i : n) :
    ∑ j, spectralFactor hG i j ^ 2 = hG.isHermitian.eigenvalues i := by
  let b := hG.isHermitian.eigenvectorBasis
  have hnorm : ∑ j, b i j ^ 2 = 1 := by
    have h := orthonormal_iff_ite.mp b.orthonormal i i
    rw [PiLp.inner_apply] at h
    simpa only [RCLike.inner_apply, conj_trivial, pow_two, ite_true, eq_self] using h
  simp_rw [spectralFactor_apply, mul_pow]
  change (∑ j, Real.sqrt (hG.isHermitian.eigenvalues i) ^ 2 * b i j ^ 2) = _
  rw [← Finset.mul_sum, hnorm, mul_one, Real.sq_sqrt (hG.eigenvalues_nonneg i)]

private def rowOrder : Option (Option (Fin 23)) ≃ Fin 25 :=
  ((finSuccEquiv 24).trans (Equiv.optionCongr (finSuccEquiv 23))).symm

private theorem rowOrder_first : rowOrder none = 0 := by
  apply rowOrder.symm.injective
  simp [rowOrder, finSuccEquiv_zero]

private theorem rowOrder_second : rowOrder (some none) = 1 := by
  apply rowOrder.symm.injective
  rw [Equiv.symm_apply_apply]
  change some none = ((finSuccEquiv 24).trans (Equiv.optionCongr (finSuccEquiv 23))) 1
  decide

/-- The raw product cap and the two saturated leading eigenvalues bound the full Gram rank. -/
private theorem raw_product_bounded_five_by_five_rank_le_eight
    (G : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hG : G.PosSemidef)
    (hcap : ∀ x y : Fin 5 → ℝ, let v := productVector x y
      v ⬝ᵥ (G *ᵥ v) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfirst : hG.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 5)
    (hsecond : hG.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 4) :
    G.rank ≤ 8 := by
  classical
  let e₅ : Index ≃ Fin 5 := Fintype.equivOfCardEq (by decide)
  let e := e₅.prodCongr e₅
  have hcard : 25 = Fintype.card (Fin 5 × Fin 5) := by decide
  let order := rowOrder.trans ((finCongr hcard).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 5 × Fin 5)))))
  let A : Option (Option (Fin 23)) → Mat5 :=
    fun i => Matrix.of fun a b => spectralFactor hG (order i) (e (a, b))
  have hF : factor A = (spectralFactor hG).submatrix order e := rfl
  have hgram : G.submatrix e e = (factor A)ᵀ * factor A := by
    rw [hF, transpose_submatrix, submatrix_mul_equiv, spectralFactor_gram]
  have hA : PencilCap A := by
    intro x y
    rw [← factor_reading, ← hgram]
    have hv : productVector x y ∘ e.symm = productVector (x ∘ e₅.symm) (y ∘ e₅.symm) := rfl
    rw [submatrix_mulVec_equiv G _ e e, ← comp_equiv_symm_dotProduct, hv]
    simpa only [comp_equiv_dotProduct_comp_equiv] using hcap (x ∘ e₅.symm) (y ∘ e₅.symm)
  have henergy (i : Option (Option (Fin 23))) :
      energy (A i) = hG.isHermitian.eigenvalues₀ (finCongr hcard (rowOrder i)) := by
    calc
      energy (A i) = ∑ a, ∑ b, spectralFactor hG (order i) (e (a, b)) ^ 2 := by
        rw [energy_sum, Finset.sum_comm]
        rfl
      _ = ∑ j, spectralFactor hG (order i) j ^ 2 := by
        let f : (Fin 5 × Fin 5) → ℝ := fun j => spectralFactor hG (order i) j ^ 2
        change (∑ a, ∑ b, f (e (a, b))) = ∑ j, f j
        exact (Fintype.sum_prod_type (fun p : Mode => f (e p))).symm.trans
          (Fintype.sum_equiv e _ f (fun _ => rfl))
      _ = _ := by
        rw [spectralFactor_row_energy]
        simp [Matrix.IsHermitian.eigenvalues, order]
  rw [← rank_submatrix G e e, hgram]
  apply rank_le_eight_of_factor A hA
  · rw [henergy, rowOrder_first]
    exact hfirst
  · rw [henergy, rowOrder_second]
    exact hsecond

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality.RawRank

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality

private abbrev Joint := Fin 5 × Fin 5

/-- The octonion compression, scaled to raw product readings, attains leading-five
sum nineteen and has rank eight. -/
theorem octonion_five_by_five_rank_eight_attainment :
    ∃ (G : Matrix Joint Joint ℝ) (hG : G.PosSemidef),
      (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (G *ᵥ productVector x y) =
        (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
      (∑ i : Fin 5, hG.isHermitian.eigenvalues₀
        (Fin.castLE (by decide : 5 ≤ Fintype.card Joint) i)) = 19 ∧
      G.rank = 8 := by
  obtain ⟨B, hB, _, hflat, hpurity⟩ := sharp_normalized_flat_five_by_five_purity.1
  let G := (25 : ℝ) • B
  have hG : G.PosSemidef := hB.smul (show (0 : ℝ) ≤ 25 by norm_num)
  have hspec (i : Fin 25) :
      hG.isHermitian.eigenvalues₀ (Fin.cast (by decide : 25 = Fintype.card Joint) i) =
        (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0 :=
    raw_spectrum_of_maximal_flat_purity B hB hflat hpurity i
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro x y
    change productVector x y ⬝ᵥ (((25 : ℝ) • B) *ᵥ productVector x y) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, hflat]
    ring
  · have hleading (i : Fin 5) :
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by decide : 5 ≤ Fintype.card Joint) i) =
          (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0 :=
      hspec (Fin.castLE (by decide : 5 ≤ 25) i)
    simp only [hleading, Fin.sum_univ_five]
    norm_num
  · classical
    rw [hG.isHermitian.rank_eq_card_non_zero_eigs]
    let e : Fin 25 ≃ Joint :=
      (finCongr (by decide : 25 = Fintype.card Joint)).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Joint)))
    have hh (i : Fin 25) : hG.isHermitian.eigenvalues (e i) ≠ 0 ↔ i.val < 8 := by
      change hG.isHermitian.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Joint))).symm (e i)) ≠ 0 ↔ _
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [show (finCongr (by decide : 25 = Fintype.card Joint)) i = Fin.cast (by decide) i from rfl,
        hspec]
      fin_cases i <;> norm_num
    let f : {i : Fin 25 // i.val < 8} ≃ Fin 8 :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans (by decide)⟩, i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_fin 8]
    exact Fintype.card_congr ((e.subtypeEquiv (fun i => (hh i).symm)).symm.trans f)

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix
  (raw_product_bounded_five_by_five_prefix_le_nineteen)

/-- Among real positive semidefinite five-by-five product-bounded Grams whose five
largest eigenvalues sum to nineteen, the greatest attained rank is eight. -/
theorem raw_product_bounded_five_by_five_greatest_rank_at_prefix_equality :
    IsGreatest {r : ℕ | ∃ (G : Matrix Joint Joint ℝ) (hG : G.PosSemidef),
      (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (G *ᵥ productVector x y) ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y)) ∧
      (∑ i : Fin 5, hG.isHermitian.eigenvalues₀
        (Fin.castLE (by decide : 5 ≤ Fintype.card Joint) i)) = 19 ∧
      G.rank = r} 8 := by
  constructor
  · obtain ⟨G, hG, hflat, hsum, hrank⟩ := octonion_five_by_five_rank_eight_attainment
    exact ⟨G, hG, fun x y => (hflat x y).le, hsum, hrank⟩
  · rintro r ⟨G, hG, hcap, hsum, rfl⟩
    have hprofile :=
      (raw_product_bounded_five_by_five_prefix_le_nineteen G hG hcap).2.2.mp hsum
    exact RawRank.raw_product_bounded_five_by_five_rank_le_eight G hG hcap hprofile.1 hprofile.2.1

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRankAtPrefixEquality
