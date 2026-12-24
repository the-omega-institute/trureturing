/- GID: D5/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/SpatialDoubleCurlPolarization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spatial double curl classifies the transverse traceless response. -/

import D5.S3.Geometry.Lorentz.GRLinearizedWavesQuadrupole4D

/-! The flat spatial double-curl symbol and its transverse-traceless readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SpatialDoubleCurlPolarization

open Matrix
open scoped Matrix BigOperators

abbrev SpatialMatrix := Matrix (Fin 3) (Fin 3) ℝ

private noncomputable def crossMatrix (k : Fin 3 → ℝ) : SpatialMatrix :=
  !![0, -k 2, k 1; k 2, 0, -k 0; -k 1, k 0, 0]

noncomputable def spatialSq (k : Fin 3 → ℝ) : ℝ :=
  k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2

private noncomputable def projectionNumerator (k : Fin 3 → ℝ) : SpatialMatrix :=
  spatialSq k • (1 : SpatialMatrix) - vecMulVec k k

private theorem doubleCurl_complement (k : Fin 3 → ℝ) (B : SpatialMatrix) :
    let C := crossMatrix k
    let Q := projectionNumerator k
    spatialSq k • ((C * B) * Cᵀ) = trace (Q * B) • Q - (Q * Bᵀ) * Q := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [crossMatrix, projectionNumerator, spatialSq, Matrix.mul_apply,
      Matrix.trace_fin_three, Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num [Matrix.cons_val] <;> ring

open D5.S3.Geometry.Lorentz.GRLinearizedWavesQuadrupole4D

private theorem transverseProj_outer (n : Fin 3 → ℝ) :
    transverseProj n = 1 - vecMulVec n n := by
  ext i j
  simp [transverseProj, Matrix.one_apply, Matrix.vecMulVec_apply]

private theorem ttProj_scale (n : Fin 3 → ℝ) (B : SpatialMatrix) (s : ℝ) :
    ttProj n (s • B) = s • ttProj n B := by
  unfold ttProj
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_sub, smul_smul]
  simp only [smul_eq_mul]
  congr 1
  rw [mul_left_comm]

private theorem crossMatrix_scale (n : Fin 3 → ℝ) (s : ℝ) :
    crossMatrix (fun i => s * n i) = s • crossMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, Matrix.smul_apply, smul_eq_mul]

/-- Unit double curl gives the negative transverse-traceless part of the transpose. -/
private theorem tt_double_curl_unit (n : Fin 3 → ℝ) (hn : IsUnitVec3 n)
    (B : SpatialMatrix) :
    ttProj n (crossMatrix n * B * (crossMatrix n)ᵀ) = -ttProj n Bᵀ := by
  let P := transverseProj n
  let C := crossMatrix n
  let R := C * B * Cᵀ
  have hns : spatialSq n = 1 := by
    simpa only [IsUnitVec3, spatialSq, Fin.sum_univ_three] using hn
  have hQ : projectionNumerator n = P := by
    dsimp only [projectionNumerator, P]
    rw [hns, one_smul, transverseProj_outer]
  have hR : R = trace (P * B) • P - (P * Bᵀ) * P := by
    have h := doubleCurl_complement n B
    dsimp only at h
    rwa [hns, one_smul, hQ] at h
  obtain ⟨_, hPP, _, htrP⟩ := transverseProj_spec n hn
  change P * P = P at hPP
  change trace P = 2 at htrP
  have hPR : P * R = R := by
    rw [hR, mul_sub, Matrix.mul_smul, hPP]
    simp only [← Matrix.mul_assoc, hPP]
  have hRP : R * P = R := by
    rw [hR, sub_mul, Matrix.smul_mul, hPP]
    rw [Matrix.mul_assoc (P * Bᵀ), hPP]
  have htraceTranspose : trace (P * Bᵀ) = trace (P * B) := by
    rw [← Matrix.trace_transpose (P * Bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      (transverseProj_spec n hn).1, Matrix.trace_mul_comm]
  have hcycle : trace ((P * Bᵀ) * P) = trace (P * B) := by
    rw [Matrix.trace_mul_comm (P * Bᵀ), ← Matrix.mul_assoc, hPP, htraceTranspose]
  have htrR : trace R = trace (P * B) := by
    rw [hR, Matrix.trace_sub, Matrix.trace_smul, htrP, hcycle]
    simp only [smul_eq_mul]
    ring
  change P * R * P - ((1 / 2 : ℝ) * trace (P * R)) • P =
    -(P * Bᵀ * P - ((1 / 2 : ℝ) * trace (P * Bᵀ)) • P)
  rw [hPR, hRP, htrR, hR, htraceTranspose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem spatialSq_pos (k : Fin 3 → ℝ) (hk : k ≠ 0) : 0 < spatialSq k := by
  have hnonneg : 0 ≤ spatialSq k :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  rcases hnonneg.eq_or_lt with hz | hp
  · exfalso
    apply hk
    have h : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 0 := hz.symm
    have h0 : k 0 = 0 := by nlinarith only [h, sq_nonneg (k 1), sq_nonneg (k 2)]
    have h1 : k 1 = 0 := by nlinarith only [h, sq_nonneg (k 0), sq_nonneg (k 2)]
    have h2 : k 2 = 0 := by nlinarith only [h, sq_nonneg (k 0), sq_nonneg (k 1)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact hp

private theorem tt_double_curl_nonzero (k : Fin 3 → ℝ) (hk : k ≠ 0)
    (B : SpatialMatrix) :
    let n := fun i => k i / Real.sqrt (spatialSq k)
    ttProj n (crossMatrix k * B * (crossMatrix k)ᵀ) =
      (-spatialSq k) • ttProj n Bᵀ := by
  let s := spatialSq k
  have hs : 0 < s := spatialSq_pos k hk
  let a := Real.sqrt s
  let n := fun i => k i / a
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs.le
  have hn : IsUnitVec3 n := by
    unfold IsUnitVec3
    simp only [Fin.sum_univ_three, n, div_pow, ← add_div, ha2]
    change s / s = 1
    exact div_self hs.ne'
  have hk' : k = fun i => a * n i := by
    funext i
    exact (mul_div_cancel₀ (k i) ha.ne').symm
  have hC : crossMatrix k = a • crossMatrix n := by
    rw [hk']
    exact crossMatrix_scale n a
  change ttProj n (crossMatrix k * B * (crossMatrix k)ᵀ) =
      (-spatialSq k) • ttProj n Bᵀ
  rw [hC, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_two, ha2, ttProj_scale, tt_double_curl_unit n hn B,
    smul_neg, neg_smul]

/-- The flat spatial response and its exact transverse-traceless kernel.
The scale argument records the signed response factor at this wave covector. -/
noncomputable def polarizationLaw (k : Fin 3 → ℝ) (scale : ℝ) : Prop :=
  ∀ B : SpatialMatrix,
    let C := crossMatrix k
    let Q := projectionNumerator k
    let R := C * B * Cᵀ
    spatialSq k • R = trace (Q * B) • Q - (Q * Bᵀ) * Q ∧
    (k ≠ 0 →
      let n := fun i => k i / Real.sqrt (spatialSq k)
      let P := transverseProj n
      ttProj n R = scale • ttProj n Bᵀ ∧
      (ttProj n R = 0 ↔ P * Bᵀ * P = ((1 / 2 : ℝ) * trace (P * Bᵀ)) • P))

/-- Double curl multiplies the transverse-traceless part of the transpose by minus the
squared spatial wave number. The invisible sector has scalar transverse compression. -/
theorem spatial_double_curl_polarization (k : Fin 3 → ℝ) :
    let scale := -spatialSq k
    polarizationLaw k scale := by
  change polarizationLaw k (-spatialSq k)
  intro B
  refine ⟨doubleCurl_complement k B, fun hk => ?_⟩
  let n := fun i => k i / Real.sqrt (spatialSq k)
  let R := crossMatrix k * B * (crossMatrix k)ᵀ
  have hscale : ttProj n R = (-spatialSq k) • ttProj n Bᵀ :=
    tt_double_curl_nonzero k hk B
  refine ⟨hscale, ?_⟩
  change ttProj n R = 0 ↔ _
  rw [hscale, smul_eq_zero, or_iff_right (neg_ne_zero.mpr (spatialSq_pos k hk).ne')]
  exact sub_eq_zero

end SpatialDoubleCurlPolarization
