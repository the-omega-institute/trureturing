/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-layer Naimark complementation and real-to-complex Gram preservation. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

section OrthogonalProjection

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def normalizedProjection (U : Submodule ℝ E)
    (e : OrthonormalBasis ι ℝ E) (a : ℝ) (i : ι) : U :=
  (Real.sqrt a)⁻¹ • U.orthogonalProjectionOnto (e i)

theorem isUNTF_normalizedProjection (U : Submodule ℝ E) (e : OrthonormalBasis ι ℝ E)
    {a : ℝ} (ha : 0 < a) (hdiag : ∀ i, ‖U.orthogonalProjectionOnto (e i)‖ ^ 2 = a) :
    IsVectorUNTF (normalizedProjection U e a) := by
  have hscale : ((Real.sqrt a)⁻¹) ^ 2 = a⁻¹ := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  refine ⟨?_, a⁻¹, inv_pos.mpr ha, ?_⟩
  · intro i
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [normalizedProjection, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hscale, hdiag]
    simp [ha.ne']
  · intro x
    simp_rw [normalizedProjection, real_inner_smul_left,
      U.inner_orthogonalProjectionOnto_eq_of_mem_right, mul_pow, hscale, ← Finset.mul_sum]
    rw [e.sum_sq_inner_right]
    rfl

/-- Complementary projections of coordinate vectors yield the normalized Naimark Gram identity. -/
theorem naimarkFromProjection [DecidableEq ι] (U : Submodule ℝ E) (e : OrthonormalBasis ι ℝ E)
    {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (hdiag : ∀ i, ‖U.orthogonalProjectionOnto (e i)‖ ^ 2 = a) :
    IsVectorUNTF (normalizedProjection U e a) ∧
    IsVectorUNTF (normalizedProjection Uᗮ e (1 - a)) ∧
    ∀ i j, i ≠ j →
      ⟪normalizedProjection Uᗮ e (1 - a) i, normalizedProjection Uᗮ e (1 - a) j⟫_ℝ =
        -(a / (1 - a)) *
          ⟪normalizedProjection U e a i, normalizedProjection U e a j⟫_ℝ := by
  have hca : 0 < 1 - a := sub_pos.mpr hb
  have hdiag' (i : ι) : ‖Uᗮ.orthogonalProjectionOnto (e i)‖ ^ 2 = 1 - a := by
    have h := Submodule.norm_sq_eq_add_norm_sq_projection (e i) U
    rw [e.orthonormal.norm_eq_one i, one_pow, hdiag] at h
    linarith
  refine ⟨isUNTF_normalizedProjection U e ha hdiag,
    isUNTF_normalizedProjection Uᗮ e hca hdiag', ?_⟩
  intro i j hij
  have off : ⟪Uᗮ.orthogonalProjectionOnto (e i), Uᗮ.orthogonalProjectionOnto (e j)⟫_ℝ =
      -⟪U.orthogonalProjectionOnto (e i), U.orthogonalProjectionOnto (e j)⟫_ℝ := by
    rw [Uᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right,
      U.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪e i, Uᗮ.starProjection (e j)⟫_ℝ = -⟪e i, U.starProjection (e j)⟫_ℝ
    rw [U.starProjection_orthogonal_val, inner_sub_right, e.orthonormal.inner_eq_zero hij, zero_sub]
  have hscale (r : ℝ) (hr : 0 ≤ r) : ((Real.sqrt r)⁻¹) ^ 2 = r⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hr]
  simp only [normalizedProjection, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← pow_two, hscale _ hca.le, ← mul_assoc ((Real.sqrt a)⁻¹),
    ← pow_two, hscale _ ha.le, off]
  field_simp [ha.ne', hca.ne']

end OrthogonalProjection

variable {D N : ℕ}

/-- Entrywise inclusion of a real synthesis matrix into the complex matrices. -/
def complexify (A : Frames ℝ D N) : Frames ℂ D N := A.map Complex.ofReal

private theorem complexify_conjTranspose (A : Frames ℝ D N) :
    (complexify A)ᴴ = complexify Aᴴ := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply]

private theorem complexify_gram (A : Frames ℝ D N) :
    (complexify A)ᴴ * complexify A = complexify (Aᴴ * A) := by
  rw [complexify_conjTranspose]
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem isUNTF_complexify {A : Frames ℝ D N} (hA : IsUNTF A) :
    IsUNTF (complexify A) := by
  constructor
  · intro i
    rw [complexify_gram]
    change Complex.ofReal ((Aᴴ * A) i i) = 1
    rw [hA.1 i, Complex.ofReal_one]
  · rw [complexify_conjTranspose]
    change A.map Complex.ofRealHom * Aᴴ.map Complex.ofRealHom = _
    rw [← Matrix.map_mul, hA.2]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.smul_apply, h]

theorem sqGram_complexify (A : Frames ℝ D N) (i j : Fin N) :
    sqGram (complexify A) i j = sqGram A i j := by
  rw [sqGram, complexify_gram, sqGram]
  exact congrArg (· ^ 2) (Complex.norm_real _)

theorem isSUNTF_complexify {R : ℕ} {A : Fin R → Frames ℝ D N} (hA : IsSUNTF A) :
    IsSUNTF (fun r => complexify (A r)) := by
  refine ⟨hA.1, fun r => isUNTF_complexify (hA.2.1 r), fun i j hij => ?_⟩
  simpa only [sqGram_complexify] using hA.2.2 i j hij

private theorem analysis_coord (A : Frames ℝ D N) (x : EuclideanSpace ℝ (Fin D))
    (i : Fin N) : (Aᴴ.toEuclideanLin x) i = ⟪column A i, x⟫_ℝ := by
  rw [PiLp.inner_apply]
  change (∑ k, Aᴴ i k * x k) = _
  simp only [Matrix.conjTranspose_apply, star_trivial, RCLike.inner_apply,
    RCLike.conj_to_real, column, WithLp.ofLp_toLp, Matrix.col_apply, mul_comm]

/-- An arbitrary real UNTF has a real Naimark complement with the exact off-diagonal
squared-Gram scaling. -/
theorem exists_realNaimarkComplement (hD : 0 < D) (hDN : D < N)
    {A : Frames ℝ D N} (hA : IsUNTF A) :
    ∃ B : Frames ℝ (N - D) N, IsUNTF B ∧
      ∀ i j, i ≠ j → sqGram B i j = ((D : ℝ) / (N - D : ℕ)) ^ 2 * sqGram A i j := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (0 : ℝ) < N := by exact_mod_cast hD.trans hDN
  have hdn : (D : ℝ) < N := by exact_mod_cast hDN
  let a : ℝ := (D : ℝ) / N
  have ha : 0 < a := div_pos hd hn
  have ha₁ : a < 1 := (div_lt_one hn).mpr hdn
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hs₂ : s ^ 2 = a := Real.sq_sqrt ha.le
  obtain ⟨hunit, htight⟩ := untf_columns A hA
  let T : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toLinearMap := s • Aᴴ.toEuclideanLin
      norm_map' := fun x => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq]
        change (∑ i, (s * (Aᴴ.toEuclideanLin x) i) ^ 2) = ‖x‖ ^ 2
        simp_rw [analysis_coord, mul_pow, hs₂, ← Finset.mul_sum]
        have h := htight x
        simp_rw [Real.norm_eq_abs, sq_abs] at h
        rw [h, ← mul_assoc]
        have hratio : a * ((N : ℝ) / D) = 1 := by
          dsimp [a]
          field_simp
        rw [hratio, one_mul] }
  let W := LinearMap.range T.toLinearMap
  let U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] W := T.equivRange
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  -- Test the coordinate projection against the range of the analysis isometry.
  have hproj (i : Fin N) :
      W.orthogonalProjectionOnto (e i) = s • U (column A i) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨x, rfl⟩ := U.surjective w
    rw [W.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_smul_left,
      U.inner_map_map]
    change ⟪e i, T x⟫_ℝ = s * ⟪column A i, x⟫_ℝ
    rw [show e = EuclideanSpace.basisFun (Fin N) ℝ from rfl, EuclideanSpace.basisFun_inner]
    change s * (Aᴴ.toEuclideanLin x) i = _
    rw [analysis_coord]
  have hdiag (i : Fin N) : ‖W.orthogonalProjectionOnto (e i)‖ ^ 2 = a := by
    rw [hproj, norm_smul, U.norm_map, hunit, mul_one, Real.norm_of_nonneg hs.le, hs₂]
  have horig (i : Fin N) : normalizedProjection W e a i = U (column A i) := by
    rw [normalizedProjection, hproj, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  obtain ⟨_, hcompl, hgram⟩ := naimarkFromProjection W e ha ha₁ hdiag
  have hW : Module.finrank ℝ W = D :=
    U.toLinearEquiv.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hdim : Module.finrank ℝ Wᗮ = N - D := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hW, finrank_euclideanSpace_fin]
    omega
  let b : OrthonormalBasis (Fin (N - D)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdim)
  let f := normalizedProjection Wᗮ e (1 - a)
  let B : Frames ℝ (N - D) N := fun k i => b.repr (f i) k
  have hcol (i : Fin N) : column B i = b.repr (f i) := by
    ext k
    rfl
  have hB : IsUNTF B := by
    apply isUNTF_synthesis (Nat.sub_pos_of_lt hDN) (f := column B)
    obtain ⟨hunit', c, hc, ht⟩ := hcompl
    refine ⟨fun i => ?_, c, hc, fun z => ?_⟩
    · rw [hcol, b.repr.norm_map, hunit']
    · have hz := ht (b.repr.symm z)
      rw [b.repr.symm.norm_map] at hz
      simp_rw [hcol, ← b.repr.symm.inner_map_map, b.repr.symm_apply_apply]
      exact hz
  refine ⟨B, hB, fun i j hij => ?_⟩
  have hfactor : a / (1 - a) = (D : ℝ) / (N - D : ℕ) := by
    rw [Nat.cast_sub hDN.le]
    dsimp [a]
    field_simp [hn.ne', sub_ne_zero.mpr (ne_of_gt hdn)]
  rw [sqGram_eq_inner, sqGram_eq_inner, hcol, hcol, b.repr.inner_map_map]
  change ‖⟪normalizedProjection Wᗮ e (1 - a) i,
    normalizedProjection Wᗮ e (1 - a) j⟫_ℝ‖ ^ 2 = _
  rw [hgram i j hij, horig, horig, U.inner_map_map, hfactor, norm_mul, norm_neg,
    mul_pow, Real.norm_eq_abs, sq_abs]

private theorem target_complement (hD : 0 < D) (hDN : D < N) :
    target (N - D) N = ((D : ℝ) / (N - D : ℕ)) ^ 2 * target D N := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hdn : (D : ℝ) < N := by exact_mod_cast hDN
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [target, target, Nat.cast_sub hDN.le]
  field_simp [hd.ne', sub_ne_zero.mpr (ne_of_gt hdn), sub_ne_zero.mpr (ne_of_gt hn)]
  ring

/-- Every layer of an arbitrary real SUNTF stack admits a Naimark complement.
The stack size and all column labels are preserved. -/
theorem exists_realSUNTF_complement {R : ℕ} (hD : 0 < D) (hDN : D < N)
    {A : Fin R → Frames ℝ D N} (hA : IsSUNTF A) :
    ∃ B : Fin R → Frames ℝ (N - D) N, IsSUNTF B ∧
      ∀ r i j, i ≠ j →
        sqGram (B r) i j = ((D : ℝ) / (N - D : ℕ)) ^ 2 * sqGram (A r) i j := by
  classical
  choose B hB hgram using fun r => exists_realNaimarkComplement hD hDN (hA.2.1 r)
  refine ⟨B, ⟨hA.1, hB, fun i j hij => ?_⟩, hgram⟩
  simp_rw [hgram _ i j hij, ← Finset.mul_sum]
  rw [mul_div_assoc, hA.2.2 i j hij, target_complement hD hDN]

/-- Real SUNTF existence is equivalent in complementary positive dimensions
at each fixed layer count. -/
theorem exists_realSUNTF_iff_complement {R : ℕ} (hD : 0 < D) (hDN : D < N) :
    (∃ A : Fin R → Frames ℝ D N, IsSUNTF A) ↔
      (∃ B : Fin R → Frames ℝ (N - D) N, IsSUNTF B) := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨B, hB, _⟩ := exists_realSUNTF_complement hD hDN hA
    exact ⟨B, hB⟩
  · rintro ⟨B, hB⟩
    obtain ⟨A, hA, _⟩ :=
      exists_realSUNTF_complement (by omega : 0 < N - D) (by omega : N - D < N) hB
    have hd : N - (N - D) = D := by omega
    exact hd ▸ ⟨A, hA⟩

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
