/- GID: D5/S3/QuadraticForms/QuadraticPsdCompletion
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive semidefinite completion for real quadratic matrix pencils. -/
import D5.S3.Weil.ZetaLinear.RankTrace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Positive semidefinite completion for quadratic real matrix pencils. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Topology
open scoped BigOperators MatrixOrder Matrix.Norms.Elementwise

namespace D5.S3.QuadraticForms.QuadraticPsdCompletion
variable {n : Type*}

section

variable [Fintype n] [DecidableEq n]
private abbrev M (n : Type*) := Matrix n n ℝ

private def QuadraticPSD (X H Y : M n) : Prop :=
  ∀ t : ℝ, (X + (2*t) • H + t^2 • Y).PosSemidef

private def HasPSDCompletion (X H Y : M n) : Prop :=
  ∃ Z : M n, (1/2 : ℝ) • (Z + Zᵀ) = H ∧ (fromBlocks X Z Zᵀ Y).PosSemidef

/-- Cauchy-Schwarz for the PSD form, using the existing Mathlib PSD-induced seminorm. -/
private theorem entry_sq_le_diagonal_product {A : M n} (hA : A.PosSemidef) (i j : n) :
    (A i j)^2 ≤ A i i * A j j := by
  let _ := A.toSeminormedAddCommGroup hA
  let _ := A.toInnerProductSpace hA
  let u : n → ℝ := Pi.single i 1
  let v : n → ℝ := Pi.single j 1
  have h := norm_inner_le_norm (𝕜 := ℝ) u v
  have hs := pow_le_pow_left₀ (norm_nonneg (inner ℝ u v)) h 2
  rw [mul_pow, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) u,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) v] at hs
  change ‖(A *ᵥ v) ⬝ᵥ u‖ ^ 2 ≤ ((A *ᵥ u) ⬝ᵥ u) * ((A *ᵥ v) ⬝ᵥ v) at hs
  simpa [u, v, dotProduct_comm, Matrix.mulVec_single_one, Real.norm_eq_abs, sq_abs] using hs

private theorem abs_entry_le_trace {A : M n} (hA : A.PosSemidef) (i j : n) :
    |A i j| ≤ A.trace := by
  have ht := hA.trace_nonneg
  have hdiag (k : n) : A k k ≤ A.trace := by
    unfold Matrix.trace
    exact Finset.single_le_sum (f := fun k => A k k) (fun k _ => hA.diag_nonneg) (Finset.mem_univ k)
  have hs := entry_sq_le_diagonal_product hA i j
  have hp := mul_le_mul (hdiag i) (hdiag j) hA.diag_nonneg ht
  have hh : (A i j)^2 ≤ A.trace ^ 2 := hs.trans (by simpa [pow_two] using hp)
  rw [← sq_abs (A i j)] at hh
  exact (sq_le_sq₀ (abs_nonneg _) ht).mp hh

omit [DecidableEq n] in
private theorem diag_congr_quad (X U : M n) (i : n) :
    (Uᵀ * X * U) i i = (fun j => U j i) ⬝ᵥ (X *ᵥ (fun j => U j i)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

private theorem trace_congr_diag (X U : M n) (t : n → ℝ) :
    (X * (U * diagonal t * Uᵀ)).trace =
      ∑ i, t i * ((fun j => U j i) ⬝ᵥ (X *ᵥ (fun j => U j i))) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Uᵀ]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, diag_congr_quad]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem dual_pairing_of_frame {X H Y : M n} (h : QuadraticPSD X H Y)
    (hY : Y.PosSemidef) (U R : M n) (t : n → ℝ) (hR : R.PosSemidef) :
    0 ≤ (X * (U * Uᵀ)).trace + 2 * (H * (U * diagonal t * Uᵀ)).trace +
      (Y * (U * diagonal (fun i => (t i)^2) * Uᵀ + R)).trace := by
  have hq (i : n) := (h (t i)).dotProduct_mulVec_nonneg (fun j => U j i)
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hq
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hq i
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
  rw [show U * Uᵀ = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ by simp,
    Matrix.mul_add, Matrix.trace_add, trace_congr_diag, trace_congr_diag, trace_congr_diag]
  simp only [one_mul]
  have hr : 0 ≤ (Y * R).trace := by
    simpa only [RCLike.re_to_real] using RHLinalg.trace_mul_nonneg_of_posSemidef hY hR
  linarith only [hs, hr]

private theorem dual_decomposition_posDef {A J D : M n} (hA : A.PosDef)
    (hJ : J.IsHermitian) (hB : (fromBlocks A J J D).PosSemidef) :
    ∃ (U R : M n) (t : n → ℝ),
      A = U * Uᵀ ∧ J = U * diagonal t * Uᵀ ∧
      D = U * diagonal (fun i => (t i)^2) * Uᵀ + R ∧ R.PosSemidef := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSt : Sᵀ = S := hS.isHermitian.eq
  have hSS : S*S = A := by
    simpa only [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hSu : IsUnit S := isUnit_mul_self_iff.mp (show IsUnit (S*S) by rw [hSS]; exact hA.isUnit)
  let _ := hSu.invertible
  let _ := hA.isUnit.invertible
  have hSi : S * S⁻¹ = 1 := Matrix.mul_inv_of_invertible _
  have hiS : S⁻¹ * S = 1 := Matrix.inv_mul_of_invertible _
  have hiSt : (S⁻¹)ᵀ = S⁻¹ := hS.isHermitian.inv.eq
  have hAi : A⁻¹ = S⁻¹*S⁻¹ := by
    rw [← Matrix.mul_one A⁻¹, Matrix.inv_mul_eq_iff_eq_mul_of_invertible]
    rw [← hSS, Matrix.mul_assoc S S, ← Matrix.mul_assoc S S⁻¹, hSi, one_mul, hSi]
  let T := S⁻¹ * J * S⁻¹
  have hT : T.IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      T, Matrix.transpose_mul, hiSt, show Jᵀ = J from hJ.eq, Matrix.mul_assoc]
  let Q : M n := hT.eigenvectorUnitary
  let t := hT.eigenvalues
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [Q, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hT.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Q, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hTd : T = Q * diagonal t * Qᵀ := by
    simpa only [Q, t, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hT.spectral_theorem
  let U := S * Q
  let R := D - J * A⁻¹ * J
  have hR : R.PosSemidef := by
    have hh := (Matrix.PosDef.fromBlocks₁₁ J D hA).mp (by simpa only [hJ.eq] using hB)
    simpa only [R, hJ.eq] using hh
  have hJt : J = S * T * S := by
    dsimp [T]
    simp only [← Matrix.mul_assoc, hSi, one_mul]
    rw [Matrix.mul_assoc, hiS, mul_one]
  refine ⟨U, R, t, ?_, ?_, ?_, hR⟩
  · rw [← hSS]
    simp only [U, Matrix.transpose_mul, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      hQQ, one_mul]
  · rw [hJt, hTd]
    simp only [U, Matrix.transpose_mul, hSt, Matrix.mul_assoc]
  · have hSq : T*T = Q * diagonal (fun i => (t i)^2) * Qᵀ := by
      rw [hTd]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQtQ, one_mul]
      rw [← Matrix.mul_assoc (diagonal t), diagonal_mul_diagonal]
      simp [pow_two]
    have hJAj : J * A⁻¹ * J = S * (T*T) * S := by
      rw [hAi, hJt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S⁻¹ S, hiS, one_mul, ← Matrix.mul_assoc S S⁻¹, hSi, one_mul]
    rw [show D = J * A⁻¹ * J + R by dsimp [R]; abel, hJAj, hSq]
    simp only [U, Matrix.transpose_mul, hSt, Matrix.mul_assoc]

private theorem dual_pairing_nonneg_posDef {X H Y A J D : M n} (h : QuadraticPSD X H Y)
    (hY : Y.PosSemidef) (hA : A.PosDef) (hJ : J.IsHermitian)
    (hB : (fromBlocks A J J D).PosSemidef) :
    0 ≤ (X*A).trace + 2*(H*J).trace + (Y*D).trace := by
  obtain ⟨U,R,t,hAA,hJJ,hDD,hR⟩ := dual_decomposition_posDef hA hJ hB
  rw [hAA,hJJ,hDD]
  exact dual_pairing_of_frame h hY U R t hR

private theorem dual_pairing_nonneg {X H Y A J D : M n} (h : QuadraticPSD X H Y)
    (hY : Y.PosSemidef) (hJ : J.IsHermitian) (hB : (fromBlocks A J J D).PosSemidef) :
    0 ≤ (X*A).trace + 2*(H*J).trace + (Y*D).trace := by
  have hA : A.PosSemidef := hB.submatrix Sum.inl
  have hX : X.PosSemidef := by simpa using h 0
  let f := (X*A).trace + 2*(H*J).trace + (Y*D).trace
  have hreg (e : ℝ) (he : 0 < e) : 0 ≤ f + e * X.trace := by
    have heI : (e • (1 : M n)).PosDef := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.posDef_diagonal_iff]
      intro i
      simpa using he
    have hBreg : (fromBlocks (A + e • (1 : M n)) J J D).PosSemidef := by
      have hz : (fromBlocks (e • (1 : M n)) (0 : M n) 0 0).PosSemidef := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
        have hd : (diagonal (Sum.elim (e • fun _ : n => (1 : ℝ)) (fun _ : n => 0))).PosSemidef := by
          apply Matrix.PosSemidef.diagonal
          intro i
          cases i <;> simp [he.le]
        rwa [← Matrix.fromBlocks_diagonal, Matrix.diagonal_zero] at hd
      simpa only [Matrix.fromBlocks_add, add_zero] using hB.add hz
    have hh := dual_pairing_nonneg_posDef h hY (Matrix.PosDef.posSemidef_add hA heI) hJ hBreg
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul] at hh
    simp only [smul_eq_mul] at hh
    dsimp [f]
    linarith only [hh]
  change 0 ≤ f
  by_contra! hf
  have htrace := hX.trace_nonneg
  let e := -f / (X.trace + 1)
  have he : 0 < e := div_pos (neg_pos.mpr hf) (by linarith only [htrace])
  have heq : e * (X.trace + 1) = -f := by
    dsimp [e]
    exact div_mul_cancel₀ _ (by linarith only [htrace])
  linarith only [hreg e he, heq, he]

end

private abbrev Block (n : Type*) := Matrix (n ⊕ n) (n ⊕ n) ℝ

private noncomputable def sym (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private theorem sym_of_transpose_eq {M : Matrix n n ℝ} (h : Mᵀ = M) :
    sym M = M := by
  rw [sym, h, ← two_smul ℝ, smul_smul]
  norm_num

private theorem sym_transpose (M : Matrix n n ℝ) : sym Mᵀ = sym M := by
  simp [sym, add_comm]

/-- Keep both diagonal blocks and the symmetric part of the cross block of a PSD matrix.
The extension to all matrices first symmetrizes the full matrix. -/
private noncomputable def completionProjection : Block n →ₗ[ℝ] Block n where
  toFun M :=
    let J := (1 / 2 : ℝ) • (sym M.toBlocks₁₂ + sym M.toBlocks₂₁)
    fromBlocks (sym M.toBlocks₁₁) J J (sym M.toBlocks₂₂)
  map_add' M N := by
    ext i j
    cases i <;> cases j <;>
      simp [sym, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul] <;> ring
  map_smul' c M := by
    ext i j
    cases i <;> cases j <;>
      simp [sym, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul] <;> ring

private theorem transpose_eq_of_isHermitian {M : Matrix n n ℝ} (h : M.IsHermitian) :
    Mᵀ = M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.eq

private theorem project_fromBlocks (X Z Y : Matrix n n ℝ)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    completionProjection (fromBlocks X Z Zᵀ Y) = fromBlocks X (sym Z) (sym Z) Y := by
  change fromBlocks (sym X) ((1 / 2 : ℝ) • (sym Z + sym Zᵀ))
    ((1 / 2 : ℝ) • (sym Z + sym Zᵀ)) (sym Y) = _
  rw [sym_of_transpose_eq hx, sym_of_transpose_eq hy, sym_transpose, ← two_smul ℝ,
    smul_smul]
  norm_num

variable [Fintype n]

private theorem trace_sym (M : Matrix n n ℝ) : (sym M).trace = M.trace := by
  rw [sym, trace_smul, trace_add, trace_transpose, smul_eq_mul]
  ring

private theorem trace_blocks (A B C D : Matrix n n ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂]

private theorem trace_completionProjection (M : Block n) :
    (completionProjection M).trace = M.trace := by
  change (fromBlocks (sym M.toBlocks₁₁) _ _ (sym M.toBlocks₂₂)).trace = _
  rw [trace_blocks, trace_sym, trace_sym, ← trace_blocks _ M.toBlocks₁₂ M.toBlocks₂₁ _,
    fromBlocks_toBlocks]

private theorem isClosed_completionProjection_image :
    IsClosed (completionProjection '' {M : Block n | M.PosSemidef}) := by
  classical
  let C : Set (Block n) := {M | M.PosSemidef}
  let P : C → Block n := fun M => completionProjection M.val
  have hP : Continuous P :=
    completionProjection.continuous_of_finiteDimensional.comp continuous_subtype_val
  have htrace : Continuous (fun M : Block n => M.trace) :=
    (Matrix.traceLinearMap (n ⊕ n) ℝ ℝ).continuous_of_finiteDimensional
  let _ : CompactlyCoherentSpace (Block n) :=
    inferInstanceAs (CompactlyCoherentSpace ((n ⊕ n) → (n ⊕ n) → ℝ))
  have hproper : IsProperMap P := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hP, ?_⟩
    intro K hK
    obtain ⟨R, hR, hbound⟩ := (hK.image htrace).isBounded.exists_pos_norm_le
    have hcompact : IsCompact (Subtype.val '' (P ⁻¹' K)) := by
      have hs : Subtype.val '' (P ⁻¹' K) =
          C ∩ (completionProjection : Block n → Block n) ⁻¹' K := by
        ext M
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        exact ⟨fun ⟨N, hN, hNM⟩ => hNM ▸ ⟨N.property, hN⟩,
          fun ⟨hM, hMproj⟩ => ⟨⟨M, hM⟩, hMproj, rfl⟩⟩
      rw [hs]
      apply (isCompact_closedBall (0 : Block n) R).of_isClosed_subset
      · exact Matrix.posSemidef_is_closed.inter
          (hK.isClosed.preimage completionProjection.continuous_of_finiteDimensional)
      · rintro M ⟨hM, hMproj⟩
        rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hR.le]
        intro i j
        rw [Real.norm_eq_abs]
        exact (abs_entry_le_trace hM i j).trans <| (le_abs_self _).trans <|
          hbound _ ⟨completionProjection M, hMproj, trace_completionProjection M⟩
    exact Subtype.isCompact_iff.mpr hcompact
  change IsClosed (completionProjection '' C)
  have hrange : Set.range P = completionProjection '' C := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
      fun ⟨x, hx, hproj⟩ => ⟨⟨x, hx⟩, hproj⟩⟩
  rw [← hrange]
  exact hproper.isClosedMap.isClosed_range

omit [Fintype n] in
private theorem transpose_sym (M : Matrix n n ℝ) : (sym M)ᵀ = sym M := by
  simp [sym, transpose_add, transpose_smul, add_comm]

omit [Fintype n] in
private theorem transpose_completionProjection (M : Block n) :
    (completionProjection M)ᵀ = completionProjection M := by
  change (fromBlocks (sym M.toBlocks₁₁)
    ((1 / 2 : ℝ) • (sym M.toBlocks₁₂ + sym M.toBlocks₂₁))
    ((1 / 2 : ℝ) • (sym M.toBlocks₁₂ + sym M.toBlocks₂₁)) (sym M.toBlocks₂₂))ᵀ = _
  simp only [fromBlocks_transpose, transpose_sym, transpose_smul, transpose_add]
  rfl

omit [Fintype n] in
private theorem fromBlocks_mem_completionProjection_image_iff (X H Y : Matrix n n ℝ) :
    fromBlocks X H H Y ∈ completionProjection '' {M : Block n | M.PosSemidef} ↔
      HasPSDCompletion X H Y := by
  constructor
  · rintro ⟨M, hM, he⟩
    have ht := transpose_eq_of_isHermitian hM.isHermitian
    have hx : M.toBlocks₁₁ᵀ = M.toBlocks₁₁ := by
      ext i j
      exact congrFun (congrFun ht (Sum.inl i)) (Sum.inl j)
    have hy : M.toBlocks₂₂ᵀ = M.toBlocks₂₂ := by
      ext i j
      exact congrFun (congrFun ht (Sum.inr i)) (Sum.inr j)
    have hz : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun ht (Sum.inr i)) (Sum.inl j)
    have hblock : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᵀ M.toBlocks₂₂ = M := by
      rw [hz, fromBlocks_toBlocks]
    rw [← hblock, project_fromBlocks _ _ _ hx hy, fromBlocks_inj] at he
    refine ⟨M.toBlocks₁₂, he.2.1, ?_⟩
    rw [← he.1, ← he.2.2.2, hblock]
    exact hM
  · rintro ⟨Z, hZ, h⟩
    refine ⟨fromBlocks X Z Zᵀ Y, h, ?_⟩
    rw [project_fromBlocks X Z Y (transpose_eq_of_isHermitian (h.submatrix Sum.inl).isHermitian)
      (transpose_eq_of_isHermitian (h.submatrix Sum.inr).isHermitian)]
    exact congrArg (fun J => fromBlocks X J J Y) hZ

private theorem trace_mul_blocks (A B C D X U V Y : Matrix n n ℝ) :
    (fromBlocks A B C D * fromBlocks X U V Y).trace =
      (A * X).trace + (B * V).trace + ((C * U).trace + (D * Y).trace) := by
  rw [fromBlocks_multiply, trace_blocks, trace_add, trace_add]

private theorem trace_sym_mul (U V : Matrix n n ℝ) : (sym U * V).trace = (U * sym V).trace := by
  have ht : (Uᵀ * V).trace = (U * Vᵀ).trace := by
    rw [← trace_transpose (Uᵀ * V), transpose_mul, transpose_transpose, trace_mul_comm]
  simp only [sym, smul_mul_assoc, add_mul, mul_smul_comm, mul_add, trace_smul, trace_add, ht]

private theorem trace_mul_completionProjection (M N : Block n) :
    (completionProjection M * N).trace = (M * completionProjection N).trace := by
  let J := (1 / 2 : ℝ) • (sym M.toBlocks₁₂ + sym M.toBlocks₂₁)
  let K := (1 / 2 : ℝ) • (sym N.toBlocks₁₂ + sym N.toBlocks₂₁)
  change (fromBlocks (sym M.toBlocks₁₁) J J (sym M.toBlocks₂₂) * N).trace =
    (M * fromBlocks (sym N.toBlocks₁₁) K K (sym N.toBlocks₂₂)).trace
  conv_lhs => rw [← fromBlocks_toBlocks N, trace_mul_blocks]
  conv_rhs => rw [← fromBlocks_toBlocks M, trace_mul_blocks]
  simp only [J, K, smul_mul_assoc, add_mul, mul_smul_comm, mul_add, trace_smul,
    trace_add, trace_sym_mul, smul_eq_mul]
  ring

private theorem exists_trace_representative {ι : Type*} [Fintype ι]
    (f : Matrix ι ι ℝ →ₗ[ℝ] ℝ) : ∃ S : Matrix ι ι ℝ, ∀ M, f M = (M * S).trace := by
  classical
  let S : Matrix ι ι ℝ := Matrix.of fun i j => f (Matrix.single j i (1 : ℝ))
  refine ⟨S, fun M => ?_⟩
  have hentry (i j : ι) (c : ℝ) : f (Matrix.single i j c) = (Matrix.single i j c * S).trace := by
    have hc : Matrix.single i j c = c • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, smul_mul_assoc, trace_smul, trace_single_mul, one_smul]
    rfl
  calc
    f M = ∑ i, ∑ j, f (Matrix.single i j (M i j)) := by
      conv_lhs => rw [matrix_eq_sum_single M]
      simp only [map_sum]
    _ = ∑ i, ∑ j, (Matrix.single i j (M i j) * S).trace := by simp only [hentry]
    _ = (M * S).trace := by
      conv_rhs => rw [matrix_eq_sum_single M]
      simp only [Finset.sum_mul, trace_sum]

/-- A nonmember of the completion cone admits the separating PSD block in the R70 interface. -/
private theorem completionSeparation (X H Y : M n) (hX : X.IsHermitian)
    (hH : H.IsHermitian) (hY : Y.IsHermitian) (hnot : ¬ HasPSDCompletion X H Y) :
    ∃ A J D : M n, J.IsHermitian ∧ (fromBlocks A J J D).PosSemidef ∧
      (X*A).trace + 2*(H*J).trace + (Y*D).trace < 0 := by
  classical
  let cone : Set (Block n) := completionProjection '' {M : Block n | M.PosSemidef}
  have hconvex : Convex ℝ cone := by
    apply Convex.linear_image _ completionProjection
    intro U hU V hV a b ha hb _
    exact (Matrix.PosSemidef.smul hU ha).add (Matrix.PosSemidef.smul hV hb)
  have houtside : fromBlocks X H H Y ∉ cone := by
    exact fun h => hnot ((fromBlocks_mem_completionProjection_image_iff X H Y).1 h)
  let _ : LocallyConvexSpace ℝ (Block n) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((n ⊕ n) → (n ⊕ n) → ℝ))
  obtain ⟨f, r, hfr, hr⟩ := geometric_hahn_banach_point_closed hconvex
    isClosed_completionProjection_image houtside
  have hr0 : r < 0 := by
    have h0 : 0 ∈ cone := ⟨0, Matrix.PosSemidef.zero, map_zero completionProjection⟩
    simpa using hr 0 h0
  have hneg : f (fromBlocks X H H Y) < 0 := hfr.trans hr0
  have hnonneg (M : Block n) (hM : M.PosSemidef) :
      0 ≤ f (completionProjection M) := by
    by_contra! hf
    let c := r / f (completionProjection M)
    have hc : 0 ≤ c := (div_pos_of_neg_of_neg hr0 hf).le
    have h := hr (completionProjection (c • M)) ⟨c • M, hM.smul hc, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul] at h
    change r < (r / f (completionProjection M)) * f (completionProjection M) at h
    rw [div_mul_cancel₀ _ hf.ne] at h
    exact (lt_irrefl r) h
  obtain ⟨S, hS⟩ := exists_trace_representative f.toLinearMap
  let T := completionProjection S
  have ht : Tᵀ = T := transpose_completionProjection S
  have hT : T.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using ht
    · intro v
      have hv : (vecMulVec v v).PosSemidef := by
        simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
      have h := hnonneg _ hv
      change 0 ≤ f.toLinearMap (completionProjection (vecMulVec v v)) at h
      rw [hS, trace_mul_completionProjection, trace_mul_comm,
        Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h
      simpa only [star_trivial] using h
  let A := sym S.toBlocks₁₁
  let J := (1 / 2 : ℝ) • (sym S.toBlocks₁₂ + sym S.toBlocks₂₁)
  let D := sym S.toBlocks₂₂
  have hj : Jᵀ = J := by
    simp only [J, transpose_smul, transpose_add, transpose_sym]
  have hfixed : completionProjection (fromBlocks X H H Y) = fromBlocks X H H Y := by
    have htH := transpose_eq_of_isHermitian hH
    calc
      completionProjection (fromBlocks X H H Y) =
          completionProjection (fromBlocks X H Hᵀ Y) := by rw [htH]
      _ = fromBlocks X (sym H) (sym H) Y :=
        project_fromBlocks _ _ _ (transpose_eq_of_isHermitian hX) (transpose_eq_of_isHermitian hY)
      _ = fromBlocks X H H Y := by rw [sym_of_transpose_eq htH]

  refine ⟨A, J, D, by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hj,
    hT, ?_⟩
  change f.toLinearMap (fromBlocks X H H Y) < 0 at hneg
  rw [← hfixed, hS, trace_mul_completionProjection] at hneg
  change (fromBlocks X H H Y * fromBlocks A J J D).trace < 0 at hneg
  rw [trace_mul_blocks] at hneg
  linarith only [hneg]

section

variable [DecidableEq n]

private theorem exists_psd_completion_of_quadratic
    {X H Y : M n} (hY : Y.PosSemidef) (h : ∀ t : ℝ, (X + (2 * t) • H + t^2 • Y).PosSemidef) :
    ∃ Z : M n, (1/2 : ℝ) • (Z + Zᵀ) = H ∧ (fromBlocks X Z Zᵀ Y).PosSemidef := by
  have hX : X.PosSemidef := by simpa using h 0
  have hh := (h 1).isHermitian.eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, show Xᵀ = X from hX.isHermitian.eq,
    show Yᵀ = Y from hY.isHermitian.eq] at hh
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have he := congrFun (congrFun hh i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
    linarith only [he]
  by_contra hn
  obtain ⟨A,J,D,hJ,hB,hneg⟩ := completionSeparation X H Y hX.isHermitian hH hY.isHermitian hn
  exact (not_lt_of_ge (dual_pairing_nonneg h hY hJ hB)) hneg

end

/-- The diagonal order-five pencil has a PSD completion, including singular left blocks. -/
private theorem fin_five_diagonal_completion (p : Fin 5 → ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ t : ℝ, (1 - diagonal p + (2 * t) • H + t^2 • (1 + diagonal p)).PosSemidef) :
    ∃ Z : Matrix (Fin 5) (Fin 5) ℝ, (1/2 : ℝ) • (Z + Zᵀ) = H ∧
      (fromBlocks (1 - diagonal p) Z Zᵀ (1 + diagonal p)).PosSemidef :=
  exists_psd_completion_of_quadratic (Matrix.PosSemidef.one.add (Matrix.PosSemidef.diagonal hp)) h

section
open Finset

variable [DecidableEq n]

private theorem diagonal_block_factor (x y : n → ℝ) (Z : Matrix n n ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i)
    (hB : (fromBlocks (diagonal x) Z Zᵀ (diagonal y)).PosSemidef) :
    ∃ L : Matrix n n ℝ, (∀ i j, Z i j = Real.sqrt (x i * y j) * L i j) ∧
      (∀ i, ∑ j, (L i j)^2 ≤ 1) ∧ (∀ j, ∑ i, (L i j)^2 ≤ 1) := by
  let a (i : n) := Real.sqrt (x i)
  let b (i : n) := Real.sqrt (y i)
  let A := diagonal (fun i => (a i)⁻¹)
  let C := diagonal (fun i => (b i)⁻¹)
  let L := A * Z * C
  have ha (i : n) : a i ^ 2 = x i := Real.sq_sqrt (hx i)
  have hb (i : n) : b i ^ 2 = y i := Real.sq_sqrt (hy i).le
  have hb0 (i : n) : b i ≠ 0 := (Real.sqrt_pos.2 (hy i)).ne'
  have hAi (i : n) : (a i)⁻¹ * x i * (a i)⁻¹ ≤ 1 := by
    by_cases h : a i = 0
    · simp [h]
    · rw [← ha]
      field_simp
      exact le_rfl
  have hCi (i : n) : (b i)⁻¹ * y i * (b i)⁻¹ = 1 := by
    rw [← hb]
    field_simp [hb0 i]
  have htop : A * diagonal x * A = diagonal (fun i => (a i)⁻¹ * x i * (a i)⁻¹) := by
    simp only [A, diagonal_mul_diagonal]
  have hbot : C * diagonal y * C = 1 := by
    simp only [C, diagonal_mul_diagonal, hCi, diagonal_one]
  have hL : Lᵀ = C * Zᵀ * A := by
    simp [L, A, C, transpose_mul, mul_assoc]
  have hscaled : (fromBlocks (A * diagonal x * A) L Lᵀ (1 : Matrix n n ℝ)).PosSemidef := by
    have h := hB.conjTranspose_mul_mul_same (fromBlocks A 0 0 C)
    have ht : (fromBlocks A 0 0 C)ᴴ = fromBlocks A 0 0 C := by
      rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
      simp [A, C]
    rw [ht, fromBlocks_multiply, fromBlocks_multiply] at h
    simpa only [zero_mul, mul_zero, zero_add, add_zero, L, hL, hbot] using h
  have hrest : (fromBlocks (1 - A * diagonal x * A) (0 : Matrix n n ℝ)
      0 0).PosSemidef := by
    let v (i : n) := 1 - (a i)⁻¹ * x i * (a i)⁻¹
    have h : (diagonal (Sum.elim v (fun _ : n => (0 : ℝ)))).PosSemidef :=
      Matrix.PosSemidef.diagonal (show 0 ≤ Sum.elim v (fun _ : n => (0 : ℝ)) by
        intro i
        cases i with
        | inl i => exact sub_nonneg.mpr (hAi i)
        | inr i => exact le_rfl)
    rw [← fromBlocks_diagonal, diagonal_zero] at h
    rw [htop, ← diagonal_one, diagonal_sub (fun _ : n => (1 : ℝ))
      (fun i => (a i)⁻¹ * x i * (a i)⁻¹)]
    exact h
  have hnorm : (fromBlocks (1 : Matrix n n ℝ) L Lᵀ (1 : Matrix n n ℝ)).PosSemidef := by
    have h := hscaled.add hrest
    rw [fromBlocks_add] at h
    simpa only [add_zero, add_comm (A * diagonal x * A), sub_add_cancel] using h
  let _ := invertibleOne (α := Matrix n n ℝ)
  have hr := (Matrix.PosDef.fromBlocks₂₂ (1 : Matrix n n ℝ) L Matrix.PosDef.one).mp
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hnorm)
  have hc := (Matrix.PosDef.fromBlocks₁₁ L (1 : Matrix n n ℝ) Matrix.PosDef.one).mp
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hnorm)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro i j
    have hLij : L i j = (a i)⁻¹ * Z i j * (b j)⁻¹ := by
      rw [show L = A * Z * C from rfl, show C = diagonal (fun j => (b j)⁻¹) from rfl,
        mul_diagonal, show A = diagonal (fun i => (a i)⁻¹) from rfl, diagonal_mul]
    rw [Real.sqrt_mul (hx i), ← show a i = Real.sqrt (x i) from rfl,
      ← show b j = Real.sqrt (y j) from rfl, hLij]
    by_cases h : a i = 0
    · have hxi : x i = 0 := by rw [← ha, h]; ring
      have hentry := entry_sq_le_diagonal_product hB (Sum.inl i) (Sum.inr j)
      simpa [h, hxi] using hentry
    · field_simp [h, hb0 j]
  · intro i
    have h := hr.diag_nonneg (i := i)
    simp only [inv_one, mul_one, conjTranspose_eq_transpose_of_trivial, Matrix.sub_apply,
      one_apply_eq, mul_apply, transpose_apply, ← pow_two] at h
    exact sub_nonneg.mp h
  · intro j
    have h := hc.diag_nonneg (i := j)
    simp only [inv_one, mul_one, conjTranspose_eq_transpose_of_trivial, Matrix.sub_apply,
      one_apply_eq, mul_apply, transpose_apply, ← pow_two] at h
    exact sub_nonneg.mp h

end

/-- Real quadrant completion with a scaled cross block and bounded squared row and column sums. -/
theorem fin_five_diagonal_completion_with_factor
    (p : Fin 5 → ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ t : ℝ, (1 - diagonal p + (2 * t) • H + t^2 • (1 + diagonal p)).PosSemidef) :
    ∃ Z L : Matrix (Fin 5) (Fin 5) ℝ,
      ((1/2 : ℝ) • (Z + Zᵀ) = H ∧
        (fromBlocks (1 - diagonal p) Z Zᵀ (1 + diagonal p)).PosSemidef) ∧
      (∀ i j, Z i j = Real.sqrt ((1 - p i) * (1 + p j)) * L i j) ∧
      (∀ i, ∑ j, (L i j)^2 ≤ 1) ∧ (∀ j, ∑ i, (L i j)^2 ≤ 1) := by
  obtain ⟨Z, hz, hZ⟩ := fin_five_diagonal_completion p H hp h
  have hx (i : Fin 5) : 0 ≤ 1 - p i := by
    have hd := (h 0).diag_nonneg (i := i)
    simpa using hd
  have hy (i : Fin 5) : 0 < 1 + p i := by linarith only [hp i]
  have hdiag : (fromBlocks (diagonal fun i => 1 - p i) Z Zᵀ
      (diagonal fun i => 1 + p i)).PosSemidef := by
    simpa only [← diagonal_sub, ← diagonal_add, diagonal_one] using hZ
  obtain ⟨L, hL, hr, hc⟩ := diagonal_block_factor _ _ Z hx hy hdiag
  exact ⟨Z, L, ⟨hz, hZ⟩, hL, hr, hc⟩

end D5.S3.QuadraticForms.QuadraticPsdCompletion
