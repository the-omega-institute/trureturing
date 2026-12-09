/- GID: D5/S3/Quantum/Foundation/RectangularSkewPurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/RectangularSkewPurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The parity-dependent sharp purity and minimum rank on a real two-by-n product fiber. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.Foundation.RectangularSkewPurity

section

private theorem det_skew_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hskew : Kᵀ = -K) (hodd : Odd (Fintype.card ι)) :
    K.det = 0 := by
  have h : K.det = -K.det := calc
    K.det = Kᵀ.det := (Matrix.det_transpose K).symm
    _ = (-K).det := congrArg Matrix.det hskew
    _ = -K.det := by rw [Matrix.det_neg, hodd.neg_one_pow, neg_one_mul]
  linarith

private theorem gram_eigenvalues_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef)
    (hG : (Kᵀ * K).IsHermitian) (i : ι) :
    hG.eigenvalues i ≤ 1 := by
  let v : ι → ℝ := ⇑(hG.eigenvectorBasis i)
  have hVV : v ⬝ᵥ v = 1 := by
    have h := hG.eigenvectorBasis.orthonormal.1 i
    have he : inner ℝ (hG.eigenvectorBasis i) (hG.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h]
      norm_num
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using he
  have hvG : (Kᵀ * K) *ᵥ v = (hG.eigenvalues i) • v := hG.mulVec_eigenvectorBasis i
  have h := hcontract.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    hvG, dotProduct_smul, smul_eq_mul, hVV, mul_one] at h
  linarith

private theorem gram_trace_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef) :
    (Kᵀ * K).trace ≤ Fintype.card ι := by
  have hg : (Kᵀ * K).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self K
  rw [hg.trace_eq_sum_eigenvalues]
  calc
    _ ≤ ∑ _ : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => gram_eigenvalues_le_one K hcontract hg j
    _ = _ := by simp

/-- Odd cardinality costs at least one unit of squared Frobenius norm. -/
private theorem gram_trace_le_card_sub_one_of_odd_skew
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (hcontract : ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef)
    (hskew : Kᵀ = -K) (hodd : Odd (Fintype.card ι)) :
    (Kᵀ * K).trace ≤ (Fintype.card ι : ℝ) - 1 := by
  have hg : (Kᵀ * K).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self K
  have hdet : (Kᵀ * K).det = 0 := by
    rw [det_mul, det_skew_odd K hskew hodd, mul_zero]
  rw [hg.det_eq_prod_eigenvalues] at hdet
  obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp hdet
  rw [hg.trace_eq_sum_eigenvalues, ← Finset.sum_erase_add _ _ hi, hz, add_zero]
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset ι).erase i, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => gram_eigenvalues_le_one K hcontract hg j
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc := Finset.card_erase_add_one hi
      exact sub_eq_of_eq_add (by exact_mod_cast hc.symm) |>.symm

end

section

variable {ι : Type*} [Fintype ι]

private theorem dotProduct_sum_elim (u v r s : ι → ℝ) :
    Sum.elim u v ⬝ᵥ Sum.elim r s = (u ⬝ᵥ r) + (v ⬝ᵥ s) := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem product_quadratic (A K L D : Matrix ι ι ℝ) (a b : ℝ) (v : ι → ℝ) :
    let w := Sum.elim (a • v) (b • v)
    w ⬝ᵥ (Matrix.fromBlocks A K L D *ᵥ w) =
      a^2 * (v ⬝ᵥ (A *ᵥ v)) + b^2 * (v ⬝ᵥ (D *ᵥ v)) +
        (a*b) * ((v ⬝ᵥ (K *ᵥ v)) + (v ⬝ᵥ (L *ᵥ v))) := by
  dsimp only
  rw [Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_sum_elim,
    mulVec_smul, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem hermitian_eq_one_of_quadratic [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (h : ∀ v, v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v) :
    M = 1 := by
  have hdiag (i : ι) : M i i = 1 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h (Pi.single i (1 : ℝ))
  ext i j
  by_cases he : i = j
  · subst j
    simp [hdiag]
  · have hs : M j i = M i j := by simpa using hM.apply i j
    have hb := h (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have hb' : M i i + M j i + (M i j + M j j) = 2 := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply, add_dotProduct,
        dotProduct_add, Pi.single_apply, he, Ne.symm he, one_add_one_eq_two] using hb
    simp [he]
    linarith [hdiag i, hdiag j]

/-- Identity-scaled real product statistics for a two-coordinate factor. -/
def Flat2 (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  ∀ (a b : ℝ) (v : ι → ℝ),
    let w := Sum.elim (a • v) (b • v)
    w ⬝ᵥ (C *ᵥ w) = (a^2+b^2) * (v ⬝ᵥ v)

theorem flat_psd_iff_skew_contraction [DecidableEq ι]
    (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    C.PosSemidef ∧ Flat2 C ↔ ∃ K : Matrix ι ι ℝ,
      Kᵀ = -K ∧ ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef ∧
      C = Matrix.fromBlocks 1 K Kᵀ 1 := by
  have schur (K : Matrix ι ι ℝ) :
      (Matrix.fromBlocks 1 K Kᵀ 1).PosSemidef ↔
        ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef := by
    let : Invertible (1 : Matrix ι ι ℝ) := ⟨1, one_mul _, mul_one _⟩
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.fromBlocks₁₁ K (1 : Matrix ι ι ℝ) Matrix.PosDef.one)
  constructor
  · rintro ⟨hp, hf⟩
    let A := C.toBlocks₁₁
    let K := C.toBlocks₁₂
    let L := C.toBlocks₂₁
    let D := C.toBlocks₂₂
    have hC : Matrix.fromBlocks A K L D = C := Matrix.fromBlocks_toBlocks C
    have hf' (a b : ℝ) (v : ι → ℝ) :
        a^2 * (v ⬝ᵥ (A *ᵥ v)) + b^2 * (v ⬝ᵥ (D *ᵥ v)) +
          (a*b) * ((v ⬝ᵥ (K *ᵥ v)) + (v ⬝ᵥ (L *ᵥ v))) =
          (a^2+b^2) * (v ⬝ᵥ v) := by
      rw [← product_quadratic, hC]
      exact hf a b v
    have ha : A = 1 :=
      hermitian_eq_one_of_quadratic _ (hp.submatrix Sum.inl).isHermitian
        fun v => by simpa using hf' 1 0 v
    have hd : D = 1 :=
      hermitian_eq_one_of_quadratic _ (hp.submatrix Sum.inr).isHermitian
        fun v => by simpa using hf' 0 1 v
    have hl : L = Kᵀ := by
      ext i j
      simpa [L, K, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.submatrix] using
        hp.isHermitian.apply (Sum.inl j) (Sum.inr i)
    have hsym : (K + Kᵀ).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp [add_comm]
    have hz : K + Kᵀ = 0 := by
      have hiden : (1 + (K + Kᵀ) : Matrix ι ι ℝ) = 1 := by
        apply hermitian_eq_one_of_quadratic _ (Matrix.isHermitian_one.add hsym)
        intro v
        have h := hf' 1 1 v
        simp only [ha, hd, hl, one_pow, one_mul, Matrix.one_mulVec] at h
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        linarith
      exact add_left_cancel (hiden.trans (add_zero 1).symm)
    have hk : Kᵀ = -K := eq_neg_of_add_eq_zero_right hz
    have he : C = Matrix.fromBlocks 1 K Kᵀ 1 := by rw [← hC, ha, hd, hl]
    exact ⟨K, hk, (schur K).mp (he ▸ hp), he⟩
  · rintro ⟨K, hk, hd, rfl⟩
    refine ⟨(schur K).mpr hd, ?_⟩
    intro a b v
    dsimp only
    rw [product_quadratic, Matrix.one_mulVec, hk, Matrix.neg_mulVec, dotProduct_neg]
    ring

private theorem trace_fromBlocks (A K L D : Matrix ι ι ℝ) :
    (Matrix.fromBlocks A K L D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem block_square_trace [DecidableEq ι] (K : Matrix ι ι ℝ) :
    let C := Matrix.fromBlocks 1 K Kᵀ 1
    (C*C).trace = 2 * (Fintype.card ι : ℝ) + 2 * (Kᵀ*K).trace := by
  dsimp only
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks]
  simp only [one_mul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_mul_comm K]
  ring

/-- Bound on the unnormalized second moment over the full real product fiber. -/
private theorem flat2_trace_square_bound [DecidableEq ι]
    (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hC : C.PosSemidef) (hF : Flat2 C) :
    (C*C).trace ≤ 2 * (Fintype.card ι : ℝ) +
      2 * ((Fintype.card ι : ℝ) - (Fintype.card ι % 2 : ℕ)) := by
  obtain ⟨K, hk, hc, rfl⟩ := (flat_psd_iff_skew_contraction C).mp ⟨hC,hF⟩
  rw [block_square_trace]
  by_cases h : Odd (Fintype.card ι)
  · have hn : Fintype.card ι % 2 = 1 := Nat.odd_iff.mp h
    have hcap := gram_trace_le_card_sub_one_of_odd_skew K hc hk h
    rw [hn, Nat.cast_one]
    linarith
  · have hn : Fintype.card ι % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
    have hcap := gram_trace_le_card K hc
    rw [hn, Nat.cast_zero, sub_zero]
    linarith

end

section

private abbrev Paired (r e : ℕ) := (Fin 2 × Fin r) ⊕ Fin e
private def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private theorem quarterTurn_skew : quarterTurnᵀ = -quarterTurn := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quarterTurn]

private theorem quarterTurn_gram : quarterTurnᵀ * quarterTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

private def pairedTurn (r : ℕ) : Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℝ :=
  Matrix.blockDiagonal fun _ : Fin r => quarterTurn

private theorem pairedTurn_skew (r : ℕ) : (pairedTurn r)ᵀ = -pairedTurn r := by
  dsimp only [pairedTurn]
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_neg]
  apply congrArg (Matrix.blockDiagonal (m := Fin 2) (n := Fin 2))
  funext i
  exact quarterTurn_skew

private theorem pairedTurn_gram (r : ℕ) : (pairedTurn r)ᵀ * pairedTurn r = 1 := by
  dsimp only [pairedTurn]
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  have h : (fun _ : Fin r => quarterTurnᵀ * quarterTurn) = 1 := by
    funext i
    exact quarterTurn_gram
  rw [h, Matrix.blockDiagonal_one]

private def paddedTurn (r e : ℕ) : Matrix (Paired r e) (Paired r e) ℝ :=
  Matrix.fromBlocks (pairedTurn r) 0 0 0

private theorem paddedTurn_skew (r e : ℕ) : (paddedTurn r e)ᵀ = -paddedTurn r e := by
  rw [paddedTurn, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp [pairedTurn_skew]

private theorem paddedTurn_gram (r e : ℕ) :
    (paddedTurn r e)ᵀ * paddedTurn r e =
      Matrix.fromBlocks (1 : Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℝ) 0 0 0 := by
  simp [paddedTurn, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, pairedTurn_gram]

private theorem paddedTurn_psd (r e : ℕ) :
    ((1 : Matrix (Paired r e) (Paired r e) ℝ) - (paddedTurn r e)ᵀ * paddedTurn r e).PosSemidef := by
  rw [paddedTurn_gram]
  let d : Paired r e → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h : (1 : Matrix (Paired r e) (Paired r e) ℝ) - Matrix.fromBlocks 1 0 0 0 =
      Matrix.diagonal d := by
    ext (i | i) (j | j) <;> simp [d, Matrix.one_apply, Matrix.diagonal_apply]
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro i
  cases i <;> simp [d]

private theorem paddedTurn_energy (r e : ℕ) :
    ((paddedTurn r e)ᵀ * paddedTurn r e).trace = 2 * (r : ℝ) := by
  rw [paddedTurn_gram]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fintype.card_prod]

/-- The squared norm cap is attained by a skew contraction in every dimension. -/
private theorem exists_skew_contraction_max_trace {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ K : Matrix ι ι ℝ, Kᵀ = -K ∧ ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef ∧
      (Kᵀ*K).trace = (Fintype.card ι : ℝ) - (Fintype.card ι % 2 : ℕ) := by
  let d := Fintype.card ι
  have hc : Fintype.card ι = Fintype.card (Paired (d / 2) (d % 2)) := by
    simp [Fintype.card_prod]
    omega
  let e : ι ≃ Paired (d / 2) (d % 2) := Fintype.equivOfCardEq hc
  let L := paddedTurn (d / 2) (d % 2)
  let K := L.submatrix e e
  have hgram : Kᵀ*K = (Lᵀ*L).submatrix e e := by
    dsimp only [K]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have htrace (M : Matrix (Paired (d / 2) (d % 2)) (Paired (d / 2) (d % 2)) ℝ) :
      (M.submatrix e e).trace = M.trace := by
    simpa [Matrix.trace, Matrix.diag] using e.sum_comp (fun i => M i i)
  refine ⟨K, ?_, ?_, ?_⟩
  · dsimp only [K, L]
    rw [Matrix.transpose_submatrix, paddedTurn_skew, Matrix.submatrix_neg]
    rfl
  · have h := (paddedTurn_psd (d / 2) (d % 2)).submatrix e
    rw [hgram]
    simpa [Matrix.submatrix_sub, Matrix.submatrix_one_equiv, L] using h
  · rw [hgram, htrace, paddedTurn_energy]
    have hd : 2 * (d / 2) + d % 2 = d := by omega
    have he : 2 * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) = d := by exact_mod_cast hd
    change _ = (d : ℝ) - ((d % 2 : ℕ) : ℝ)
    linarith

/-- The exact square trace of the two-by-arbitrary flat positive fiber. -/
private theorem flat2_trace_square_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsGreatest
      {z : ℝ | ∃ C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        C.PosSemidef ∧ Flat2 C ∧ (C*C).trace = z}
      (2 * (Fintype.card ι : ℝ) + 2 * ((Fintype.card ι : ℝ) - (Fintype.card ι % 2 : ℕ))) := by
  constructor
  · obtain ⟨K, hk, hd, ht⟩ := exists_skew_contraction_max_trace (ι := ι)
    let C := Matrix.fromBlocks 1 K Kᵀ 1
    obtain ⟨hpos, hflat⟩ := (flat_psd_iff_skew_contraction C).mpr ⟨K,hk,hd,rfl⟩
    refine ⟨C,hpos,hflat,?_⟩
    dsimp only [C]
    rw [block_square_trace, ht]
  · rintro z ⟨C,hpos,hflat,rfl⟩
    exact flat2_trace_square_bound C hpos hflat

end

section

variable {ι : Type*} [Fintype ι]

/-- The product statistics of the normalized uniform matrix. -/
def UnitFlat2 (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  ∀ (a b : ℝ) (v : ι → ℝ),
    let w := Sum.elim (a • v) (b • v)
    w ⬝ᵥ (B *ᵥ w) = (2 * (Fintype.card ι : ℝ))⁻¹ * ((a^2+b^2) * (v ⬝ᵥ v))

private theorem uniform_smul {d : ℝ} (hd : d ≠ 0)
    (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Flat2 (d • B) ↔ ∀ (a b : ℝ) (v : ι → ℝ),
      let w := Sum.elim (a • v) (b • v)
      w ⬝ᵥ (B *ᵥ w) = d⁻¹ * ((a^2+b^2) * (v ⬝ᵥ v)) := by
  unfold Flat2
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor <;> intro h a b v
  · have hh := h a b v
    rwa [eq_inv_mul_iff_mul_eq₀ hd]
  · rw [h a b v, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

private theorem trace_square_smul (d : ℝ)
    (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ((d • B) * (d • B)).trace = d^2 * (B*B).trace := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, pow_two]

/-- For any nonempty finite second factor, the normalized real product fiber
has the exact maximum purity n⁻¹ − (n mod 2)/(2 n²). -/
theorem normalized_flat2_purity_sharp [DecidableEq ι] [Nonempty ι] :
    IsGreatest
      {p : ℝ | ∃ B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        B.PosSemidef ∧ UnitFlat2 B ∧ (B*B).trace = p}
      ((Fintype.card ι : ℝ)⁻¹ - (Fintype.card ι % 2 : ℕ) / (2 * (Fintype.card ι : ℝ)^2)) := by
  let n : ℝ := Fintype.card ι
  let d : ℝ := 2 * n
  let m : ℝ := (Fintype.card ι % 2 : ℕ)
  have hn : 0 < n := by positivity
  have hd : 0 < d := by positivity
  have hform : (2*n+2*(n-m))/d^2 = n⁻¹ - m/(2*n^2) := by
    dsimp only [d]
    field_simp
    ring
  change IsGreatest _ (n⁻¹ - m/(2*n^2))
  rw [← hform]
  constructor
  · obtain ⟨C, hc, hf, ht⟩ := (flat2_trace_square_sharp (ι := ι)).1
    let B := d⁻¹ • C
    have hB : d • B = C := by
      dsimp only [B]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    refine ⟨B, hc.smul (inv_nonneg.mpr hd.le), (uniform_smul hd.ne' B).mp (hB.symm ▸ hf), ?_⟩
    apply (eq_div_iff (pow_ne_zero _ hd.ne')).mpr
    rw [mul_comm, ← trace_square_smul, hB]
    exact ht
  · rintro p ⟨B, hp, hf, rfl⟩
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    rw [mul_comm, ← trace_square_smul]
    exact flat2_trace_square_bound (d • B) (hp.smul hd.le) ((uniform_smul hd.ne' B).mpr hf)

/-- The normalization in the flat model forces trace one whenever the second factor is nonempty. -/
private theorem unitFlat2_trace [DecidableEq ι] [Nonempty ι]
    (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hP : B.PosSemidef) (hF : UnitFlat2 B) :
    B.trace = 1 := by
  let d : ℝ := 2 * (Fintype.card ι : ℝ)
  have hd : 0 < d := by positivity
  have hf' : Flat2 (d • B) := (uniform_smul hd.ne' B).mpr hF
  obtain ⟨K, _, _, hC⟩ := (flat_psd_iff_skew_contraction (d • B)).mp ⟨hP.smul hd.le,hf'⟩
  have h := congrArg Matrix.trace hC
  simp only [Matrix.trace_smul, smul_eq_mul] at h
  have hR : (Matrix.fromBlocks (1 : Matrix ι ι ℝ) K Kᵀ 1).trace = d := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, d, two_mul]
  rw [hR] at h
  apply mul_left_cancel₀ hd.ne'
  simpa only [mul_one] using h

end

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem rank_direct_sum (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  let f := (Matrix.fromBlocks A 0 0 D).mulVecLin
  let g := A.mulVecLin.prodMap D.mulVecLin
  have he : e.toLinearMap.comp f = g.comp e.toLinearMap := by
    ext x i
    all_goals (simp [e, f, g, Matrix.fromBlocks_mulVec]; rfl)
  have hr : f.range.map e.toLinearMap = A.mulVecLin.range.prod D.mulVecLin.range := by
    rw [← LinearMap.range_comp, he, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top, LinearMap.range_prodMap]
  change Module.finrank ℝ f.range =
    Module.finrank ℝ A.mulVecLin.range + Module.finrank ℝ D.mulVecLin.range
  rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective f.range).finrank_eq, hr,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Rank separates under Schur elimination, even if the leading index type is empty. -/
private theorem block_rank [DecidableEq ι] (K : Matrix ι ι ℝ) :
    (Matrix.fromBlocks 1 K Kᵀ 1).rank =
      Fintype.card ι + ((1 : Matrix ι ι ℝ) - Kᵀ*K).rank := by
  let D := (1 : Matrix ι ι ℝ) - Kᵀ*K
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 Kᵀ 1
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 K 0 1
  let F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 D
  have hL : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,isUnit_one⟩)
  have hR : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩)
  have he : Matrix.fromBlocks 1 K Kᵀ 1 = L * F * R := by
    dsimp only [L,F,R,D]
    simp [Matrix.fromBlocks_multiply]
  rw [he, Matrix.rank_mul_eq_left_of_isUnit_det R _ hR,
    Matrix.rank_mul_eq_right_of_isUnit_det L _ hL]
  dsimp only [F,D]
  rw [rank_direct_sum, Matrix.rank_one]

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem defect_eigenvalue_one (K : Matrix ι ι ℝ)
    (hskew : Kᵀ = -K) (hodd : Odd (Fintype.card ι))
    (hD : ((1 : Matrix ι ι ℝ) - Kᵀ*K).IsHermitian) :
    ∃ i, hD.eigenvalues i = 1 := by
  let D := (1 : Matrix ι ι ℝ) - Kᵀ*K
  change ∃ i, hD.eigenvalues i = 1
  have hs : (1 : ℝ) ∈ spectrum ℝ D := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    change D.charpoly.eval 1 = 0
    rw [Matrix.eval_charpoly]
    have h : Matrix.scalar ι (1 : ℝ) - D = Kᵀ*K := by simp [D]
    rw [h, Matrix.det_mul, det_skew_odd K hskew hodd, mul_zero]
  rw [hD.spectrum_real_eq_range_eigenvalues] at hs
  exact hs

private theorem psd_trace_zero_iff_rank_zero (D : Matrix ι ι ℝ) (hD : D.PosSemidef) :
    D.trace = 0 ↔ D.rank = 0 := by
  rw [hD.trace_eq_zero_iff, hD.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff]
  constructor
  · intro h
    have he := hD.isHermitian.eigenvalues_eq_zero_iff.mpr h
    exact ⟨fun i => i.property (congrFun he i)⟩
  · intro h
    apply hD.isHermitian.eigenvalues_eq_zero_iff.mp
    funext i
    exact not_not.mp fun hn => h.false ⟨i,hn⟩

private theorem psd_eigenvalue_one_trace_rank (D : Matrix ι ι ℝ) (hD : D.PosSemidef)
    (i : ι) (hi : hD.isHermitian.eigenvalues i = 1) :
    1 ≤ D.rank ∧ (D.trace = 1 ↔ D.rank = 1) := by
  let ev := hD.isHermitian.eigenvalues
  change ev i = 1 at hi
  have hnon (j : ι) : 0 ≤ ev j := hD.eigenvalues_nonneg j
  let i' : {j // ev j ≠ 0} := ⟨i, hi.trans_ne (by norm_num)⟩
  have hrank := hD.isHermitian.rank_eq_card_non_zero_eigs
  change D.rank = Fintype.card {j // ev j ≠ 0} at hrank
  have hpos : 0 < Fintype.card {j // ev j ≠ 0} := Fintype.card_pos_iff.mpr ⟨i'⟩
  refine ⟨by omega, ?_⟩
  rw [hD.isHermitian.trace_eq_sum_eigenvalues, hrank]
  change (∑ j, ev j) = 1 ↔ Fintype.card {j // ev j ≠ 0} = 1
  have hcancel (x : ℝ) : x + 1 = 1 ↔ x = 0 := by constructor <;> intro hx <;> linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi, hcancel,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon j), Fintype.card_eq_one_iff]
  constructor
  · intro h
    refine ⟨i', fun j => Subtype.ext ?_⟩
    by_contra hji
    exact j.property (h j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩))
  · rintro ⟨j, hj⟩ t ht
    by_contra htz
    have hh := (hj ⟨t, htz⟩).trans (hj i').symm
    exact (Finset.mem_erase.mp ht).1 (congrArg Subtype.val hh)

/-- The PSD Schur defect has at least the parity rank, and reaches that rank
exactly when its trace is equal to the parity. -/
private theorem skew_defect_trace_rank (K : Matrix ι ι ℝ) (hskew : Kᵀ = -K)
    (hD : ((1 : Matrix ι ι ℝ) - Kᵀ*K).PosSemidef) :
    let D := (1 : Matrix ι ι ℝ) - Kᵀ*K
    Fintype.card ι % 2 ≤ D.rank ∧ (D.trace = (Fintype.card ι % 2 : ℕ) ↔
      D.rank = Fintype.card ι % 2) := by
  dsimp only
  by_cases ho : Odd (Fintype.card ι)
  · have hpar := Nat.odd_iff.mp ho
    rw [hpar, Nat.cast_one]
    obtain ⟨i, hi⟩ := defect_eigenvalue_one K hskew ho hD.isHermitian
    exact psd_eigenvalue_one_trace_rank _ hD i hi
  · have hpar := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
    rw [hpar, Nat.cast_zero]
    exact ⟨Nat.zero_le _, psd_trace_zero_iff_rank_zero _ hD⟩

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem flat2_trace_sq_eq_iff_rank (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hP : C.PosSemidef) (hF : Flat2 C) :
    Fintype.card ι + Fintype.card ι % 2 ≤ C.rank ∧
      ((C*C).trace = 2 * (Fintype.card ι : ℝ) + 2 *
        ((Fintype.card ι : ℝ) - (Fintype.card ι % 2 : ℕ)) ↔
          C.rank = Fintype.card ι + Fintype.card ι % 2) := by
  obtain ⟨K, hk, hD, rfl⟩ := (flat_psd_iff_skew_contraction C).mp ⟨hP,hF⟩
  have hb := skew_defect_trace_rank K hk hD
  dsimp only at hb
  rw [block_rank, block_square_trace]
  refine ⟨Nat.add_le_add_left hb.1 _, ?_⟩
  rw [Nat.add_left_cancel_iff, ← hb.2, Matrix.trace_sub, Matrix.trace_one]
  constructor <;> intro h <;> linarith

/-- Each input in the normalized fiber has rank at least n + (n mod 2).
Exactly that rank characterizes attainment of the purity bound. -/
theorem normalized_flat2_purity_eq_iff_rank [Nonempty ι]
    (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hP : B.PosSemidef) (hF : UnitFlat2 B) :
    let rank := fun A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => A.rank
    Fintype.card ι + Fintype.card ι % 2 ≤ rank B ∧
      ((B*B).trace = (Fintype.card ι : ℝ)⁻¹ -
        (Fintype.card ι % 2 : ℕ) / (2 * (Fintype.card ι : ℝ)^2) ↔
          rank B = Fintype.card ι + Fintype.card ι % 2) ∧ B.trace = 1 := by
  dsimp only
  let n : ℝ := Fintype.card ι
  let d : ℝ := 2 * n
  let m : ℝ := (Fintype.card ι % 2 : ℕ)
  have hn : 0 < n := by positivity
  have hd : 0 < d := by positivity
  let C := d • B
  have hC : Flat2 C := by
    intro a b v
    let w := Sum.elim (a • v) (b • v)
    change w ⬝ᵥ (C *ᵥ w) = _
    have hh : w ⬝ᵥ (B *ᵥ w) = d⁻¹ * ((a^2+b^2) * (v ⬝ᵥ v)) := hF a b v
    dsimp only [C]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hh, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul]
  have hrank : C.rank = B.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero hd.ne')
  have htrace : (C*C).trace = d^2 * (B*B).trace := by
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, pow_two]
  have hform : d^2 * (n⁻¹ - m/(2*n^2)) = 2*n+2*(n-m) := by
    dsimp only [d]
    field_simp
    ring
  have h := flat2_trace_sq_eq_iff_rank C (hP.smul hd.le) hC
  change (_ ≤ C.rank) ∧ ((C*C).trace = 2*n+2*(n-m) ↔ _) at h
  rw [hrank, htrace, ← hform, mul_right_inj' (pow_ne_zero _ hd.ne')] at h
  exact ⟨h.1, h.2, unitFlat2_trace B hP hF⟩

/-- The lower rank bound is attained in the normalized real product fiber. -/
theorem normalized_flat2_rank_minimum [Nonempty ι] :
    let rank := fun A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => A.rank
    IsLeast
      {r : ℕ | ∃ B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        B.PosSemidef ∧ UnitFlat2 B ∧ rank B = r}
      (Fintype.card ι + Fintype.card ι % 2) := by
  dsimp only
  constructor
  · obtain ⟨B, hP, hF, hPurity⟩ := (normalized_flat2_purity_sharp (ι := ι)).1
    exact ⟨B,hP,hF,(normalized_flat2_purity_eq_iff_rank B hP hF).2.1.mp hPurity⟩
  · rintro r ⟨B,hP,hF,rfl⟩
    exact (normalized_flat2_purity_eq_iff_rank B hP hF).1

end

end D5.S3.Quantum.Foundation.RectangularSkewPurity
