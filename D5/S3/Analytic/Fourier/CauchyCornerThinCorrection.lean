/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full trace norm of the two-row approximation to a thin Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerThin
import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.Dilation
import D5.S0.Observation.MatrixTracePowerSum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Trace-norm identity for the two-row Cauchy approximation -/

set_option autoImplicit false

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder MatrixOrder InnerProductSpace
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace)
open D5.S3.Quantum.Analysis.TraceClass (isometricSandwich isometricSandwich_traceNorm)
open D5.S3.Quantum.Analysis.TraceClass.Dilation (traceNorm_star_eq)
open D5.S0.Observation.MatrixTracePowerSum (trace_pow_add_two)

namespace D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "E₂" => EuclideanSpace ℂ (Fin 2)
local notation "Φ" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

private theorem traceNorm_sq_of_two_row_factorization (J : E₂ →ₗᵢ[ℂ] H)
    (F : H →L[ℂ] H) (hF : IsTraceClass F) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : G.PosSemidef) (hGram : F * star F = isometricSandwich J (Φ G)) :
    traceNorm F hF ^ 2 = G.trace.re + 2 * Real.sqrt G.det.re := by
  let J₀ := J.toContinuousLinearMap
  let S := Φ (CFC.sqrt G)
  let P := isometricSandwich J S
  have hS : 0 ≤ S := map_nonneg Φ (CFC.sqrt_nonneg G)
  have hP : 0 ≤ P := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    simpa only [P, isometricSandwich, J₀, comp_assoc] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).conj_adjoint J₀
  have hleft : J₀.adjoint ∘L J₀ = 1 :=
    (norm_map_iff_adjoint_comp_self _).mp J.norm_map
  have hSsq : S * S = Φ G := by
    change Φ (CFC.sqrt G) * Φ (CFC.sqrt G) = Φ G
    rw [← map_mul, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have hPsq : P * P = F * star F := by
    rw [hGram, ← hSsq]
    have hcancel (x : E₂) : J₀.adjoint (J₀ x) = x := DFunLike.congr_fun hleft x
    ext1 x
    change J₀ (S (J₀.adjoint (J₀ (S (J₀.adjoint x))))) = J₀ (S (S (J₀.adjoint x)))
    rw [hcancel]
  have habs : CFC.abs (star F) = P := by
    change CFC.sqrt (star (star F) * star F) = P
    rw [star_star]
    exact CFC.sqrt_unique hPsq hP
  obtain ⟨hPtc, htransport⟩ :=
    isometricSandwich_traceNorm J S (isTraceClass_of_finiteDimensional S)
  have hsame : traceNorm (star F) (isTraceClass_star hF) = traceNorm P hPtc := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
    rw [traceNorm_eq_of_hilbertBasis (isTraceClass_star hF) b,
      traceNorm_eq_of_hilbertBasis hPtc b, habs,
      CFC.abs_of_nonneg P hP]
  have hfinite :
      traceNorm S (isTraceClass_of_finiteDimensional S) = (CFC.sqrt G).trace.re := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ E₂
    let : Finite w := b.orthonormal.linearIndependent.finite
    let : Fintype w := Fintype.ofFinite w
    rw [traceNorm_eq_of_hilbertBasis _ b, CFC.abs_of_nonneg S hS, tsum_fintype,
      ← Complex.re_sum]
    have ht : LinearMap.trace ℂ E₂ S.toLinearMap = (CFC.sqrt G).trace := by
      change LinearMap.trace ℂ _ (Matrix.toEuclideanLin (CFC.sqrt G)) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    rw [← ht, trace_eq_sum_inner_hilbertBasis_of_finiteDimensional _ b, tsum_fintype]
  rw [← traceNorm_star_eq hF, hsame, htransport, hfinite]
  have hR : (CFC.sqrt G).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hi := (Complex.nonneg_iff.mp hR.trace_nonneg).2
  have hdet : (CFC.sqrt G).det = (Real.sqrt G.det.re : ℂ) := by
    rw [hG.det_sqrt, RCLike.sqrt_of_nonneg hG.det_nonneg]
    rfl
  have hs := congrArg Complex.re (trace_pow_add_two (CFC.sqrt G) 0)
  norm_num [pow_two] at hs
  rw [CFC.sqrt_mul_sqrt_self G hG.nonneg, hdet] at hs
  norm_num [Complex.sub_re, Complex.mul_re, hi.symm] at hs
  nlinarith only [hs]

/-- The squared full trace norm of two rank-one terms with orthonormal output vectors.
The input Gram matrix can be singular, including when either input vector vanishes. -/
theorem traceNorm_sq_two_rows (u v : Fin 2 → H) (hu : Orthonormal ℂ u) :
    ‖rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1)‖ ^ 2 =
      (Matrix.gram ℂ v).trace.re + 2 * Real.sqrt (Matrix.gram ℂ v).det.re := by
  classical
  let b : OrthonormalBasis (Fin 2) ℂ E₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let j : E₂ →ₗ[ℂ] H := b.toBasis.constr ℂ u
  have hj (i : Fin 2) : j (b.toBasis i) = u i := b.toBasis.constr_basis ℂ u i
  have hju : Orthonormal ℂ (j ∘ b.toBasis) :=
    (show j ∘ b.toBasis = u from funext hj).symm ▸ hu
  let J : E₂ →ₗᵢ[ℂ] H := j.isometryOfOrthonormal
    (b.coe_toBasis.symm ▸ b.orthonormal) hju
  let K : E₂ →L[ℂ] H := (b.toBasis.constr ℂ v).toContinuousLinearMap
  let T := rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1)
  have hJ (i : Fin 2) : J (b i) = u i := hj i
  have hK (i : Fin 2) : K (b i) = v i := b.toBasis.constr_basis ℂ v i
  have hT : T.1 = J.toContinuousLinearMap ∘L K.adjoint := by
    ext1 x
    change rankOne ℂ (u 0) (v 0) x + rankOne ℂ (u 1) (v 1) x = J (K.adjoint x)
    conv_rhs => rw [← b.sum_repr' (K.adjoint x)]
    simp only [Fin.sum_univ_two, map_add, map_smul, hJ, adjoint_inner_right, hK, rankOne_apply]
  have hG : K.adjoint ∘L K = Φ (Matrix.gram ℂ v) := by
    apply ContinuousLinearMap.coe_injective
    change (K.adjoint ∘L K).toLinearMap = Matrix.toEuclideanLin (Matrix.gram ℂ v)
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [LinearMap.toMatrix_toLin]
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr ((K.adjoint ∘L K) (b j)) i = _
    rw [OrthonormalBasis.repr_apply_apply, comp_apply, adjoint_inner_right, hK, hK]
    rfl
  have hGram : T.1 * star T.1 = isometricSandwich J (Φ (Matrix.gram ℂ v)) := by
    rw [hT, star_eq_adjoint, adjoint_comp, adjoint_adjoint, ← hG]
    simp only [mul_def, isometricSandwich, comp_assoc]
  change ‖T‖ ^ 2 = _
  rw [TraceClass.norm_eq_traceNorm T]
  exact traceNorm_sq_of_two_row_factorization J T.1 (TraceClass.isTraceClass_coe T)
    _ (Matrix.posSemidef_gram ℂ v) hGram

/-- Squared full trace norm after the real triangular change to centered output rows. -/
private theorem centered_two_row_traceNorm_sq (u : Fin 2 → H) (hu : Orthonormal ℂ u)
    (q p : H) (a b c : ℝ) :
    ‖rankOneTrace (u 0) ((a : ℂ) • q + (b : ℂ) • p) +
        rankOneTrace (u 1) ((c : ℂ) • p)‖ ^ 2 =
      a ^ 2 * ‖q‖ ^ 2 + 2 * a * b * (⟪q, p⟫_ℂ).re + (b ^ 2 + c ^ 2) * ‖p‖ ^ 2 +
        2 * Real.sqrt (a ^ 2 * c ^ 2 * (‖q‖ ^ 2 * ‖p‖ ^ 2 - ‖⟪q, p⟫_ℂ‖ ^ 2)) := by
  let v : Fin 2 → H := ![(a : ℂ) • q + (b : ℂ) • p, (c : ℂ) • p]
  have h₀ : v 0 = (a : ℂ) • q + (b : ℂ) • p := rfl
  have h₁ : v 1 = (c : ℂ) • p := rfl
  rw [← h₀, ← h₁, traceNorm_sq_two_rows u v hu]
  have hvtrace : (Matrix.gram ℂ v).trace.re =
      a ^ 2 * ‖q‖ ^ 2 + 2 * a * b * (⟪q, p⟫_ℂ).re + (b ^ 2 + c ^ 2) * ‖p‖ ^ 2 := by
    simp only [Matrix.trace_fin_two, Matrix.gram_apply, h₀, h₁,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal, ← inner_conj_symm p q,
      pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hvdet : (Matrix.gram ℂ v).det.re =
      a ^ 2 * c ^ 2 * (‖q‖ ^ 2 * ‖p‖ ^ 2 - ‖⟪q, p⟫_ℂ‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Matrix.det_fin_two, Matrix.gram_apply, h₀, h₁,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal, ← inner_conj_symm p q,
      pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hvtrace, hvdet]

/-- The squared trace norm with the coefficients of the normalized Cauchy rows. -/
private theorem cauchy_centered_rows_traceNorm_sq (u : Fin 2 → H) (hu : Orthonormal ℂ u)
    (q p : H) {r : ℝ} (hr : 0 ≤ r) :
    ‖rankOneTrace (u 0) ((Real.sqrt r : ℂ) • q +
        ((Real.sqrt r * r / 2 : ℝ) : ℂ) • p) +
        rankOneTrace (u 1) (((Real.sqrt r * r / Real.sqrt 12 : ℝ) : ℂ) • p)‖ ^ 2 =
      r * ‖q‖ ^ 2 + r ^ 2 * (⟪q, p⟫_ℂ).re + r ^ 3 / 3 * ‖p‖ ^ 2 +
        2 * Real.sqrt (r ^ 4 / 12 * (‖q‖ ^ 2 * ‖p‖ ^ 2 - ‖⟪q, p⟫_ℂ‖ ^ 2)) := by
  rw [centered_two_row_traceNorm_sq u hu q p]
  have hroot := Real.sq_sqrt hr
  have h₁ : 2 * Real.sqrt r * (Real.sqrt r * r / 2) = r ^ 2 := by
    calc
      _ = (Real.sqrt r) ^ 2 * r := by ring
      _ = r ^ 2 := by rw [hroot]; ring
  have h₂ : (Real.sqrt r * r / 2) ^ 2 = r ^ 3 / 4 := by
    rw [div_pow, mul_pow, hroot]
    ring
  have h₃ : (Real.sqrt r * r / Real.sqrt 12) ^ 2 = r ^ 3 / 12 := by
    rw [div_pow, mul_pow, hroot, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    ring
  rw [h₁, h₂, h₃, hroot]
  congr 1
  · ring
  · congr 2
    ring

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal
open CauchyCornerThin.Rows
open CauchyCornerTrace (denom denom_re)
open CauchyCornerTail
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace_norm)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private theorem thin_rank_two_remainder {r θ : ℝ} {J : Set ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hJ : MeasurableSet J) (hpos : J ⊆ Ioi 0)
    (hvalue : (∫ y in J, (1 + y ^ 2)⁻¹) = θ) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK))
      (hu : MemLp (rowConstant r) 2 vol) (hw : MemLp (rowCoordinate r) 2 vol)
      (hq : MemLp (inputFactor J) 2 vol)
      (hp : MemLp (fun y => inputFactor J y * (denom 1 0 y)⁻¹) 2 vol),
      ‖TraceClass.ofOperator (integralKernelOp vol (tailKernel 1 r J) hK) hT -
        (rankOneTrace (hu.toLp _) (hq.star.toLp _) +
          rankOneTrace (hw.toLp _) (hp.star.toLp _))‖ ≤
        Real.sqrt (r * θ) * r ^ 2 / (Real.sqrt 3 * (1 - r)) := by
  obtain ⟨hK, hT, _⟩ := cauchy_corner_tail_trace 1 r 0 J zero_lt_one hr le_rfl hJ hpos
  obtain ⟨hu, _⟩ := rowConstant_norm hr
  obtain ⟨hw, hnw⟩ := rowCoordinate_norm hr
  obtain ⟨hv, hnv⟩ := inputFactor_norm hJ hvalue
  let T := integralKernelOp vol (tailKernel 1 r J) hK
  let W := TraceClass.ofOperator T hT
  let L := rankOneTrace (hu.toLp _) (hv.star.toLp _)
  let M := rankOneTrace (hw.toLp _) (hv.star.toLp _)
  let b : ℝ → ℂ := fun y => (denom 1 0 y)⁻¹
  have hb₁ (y : ℝ) : ‖b y‖ ≤ 1 := by
    dsimp [b]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (denom_zero_row_norm y)
  have ha₁ (x : ℝ) : ‖rowCoordinate r x‖ ≤ r := by
    by_cases hx : x ∈ Ioo (0 : ℝ) r
    · simpa [rowCoordinate, hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        using hx.2.le
    · simp [rowCoordinate, hx, hr]
  have ha : MemLp (rowCoordinate r) ∞ vol := by
    apply memLp_top_of_bound _ r (.of_forall ha₁)
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have hb : MemLp b ∞ vol := by
    apply memLp_top_of_bound _ 1 (.of_forall hb₁)
    apply Measurable.aestronglyMeasurable
    unfold b denom
    fun_prop
  let A := mulOp vol (rowCoordinate r) ha
  let B := mulOp vol b hb
  have hA : ‖A‖ ≤ r := multiplier_norm hr ha ha₁
  have hB : ‖B‖ ≤ 1 := multiplier_norm zero_le_one hb hb₁
  have hAL : A * L.1 = M.1 := by
    ext1 f
    apply Lp.ext
    filter_upwards [mulOp_ae vol (rowCoordinate r) ha (L.1 f),
      rankOneTrace_ae hu hv f, rankOneTrace_ae hw hv f] with x hx hL hM
    change (A (L.1 f)) x = (M.1 f) x
    rw [hx, hL, hM, ← mul_assoc]
    by_cases h : x ∈ Ioo (0 : ℝ) r <;> simp [rowCoordinate, rowConstant, h]
  let weighted : ℝ × ℝ → ℂ := fun p =>
    rowCoordinate r p.1 * tailKernel 1 r J p * b p.2
  obtain ⟨hWeighted, hATB⟩ : ∃ h : MemLp weighted 2 volPair,
      A * T * B = integralKernelOp vol weighted h := by
    change ∃ h : MemLp weighted 2 volPair, A ∘L T ∘L B = integralKernelOp vol weighted h
    exact ⟨_, integralKernelOp_mulOp_both vol _ hK _ _ ha hb⟩
  have hpoint (x y : ℝ) :
      tailKernel 1 r J (x, y) = rowConstant r x * inputFactor J y + weighted (x, y) := by
    by_cases hx : x ∈ Ioo (0 : ℝ) r <;> by_cases hy : y ∈ J
    · have hxy : (x, y) ∈ Ioo 0 r ×ˢ J := ⟨hx, hy⟩
      have hne (u : ℝ) : denom 1 u y ≠ 0 := by
        intro h
        have hd := denom_re 1 u y
        rw [h, Complex.zero_re] at hd
        norm_num at hd
      simp only [weighted, tailKernel, rowConstant, inputFactor, rowCoordinate, b,
        indicator_of_mem hxy, indicator_of_mem hx, indicator_of_mem hy, one_mul]
      field_simp [hne x, hne 0]
      simp [denom]
      ring
    all_goals simp [weighted, tailKernel, rowConstant, inputFactor, rowCoordinate,
      indicator_apply, hx, hy]
  have hTL : T = L.1 + A * T * B := by
    rw [hATB]
    ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae vol (tailKernel 1 r J) hK f,
      integralKernelOp_ae vol weighted hWeighted f, rankOneTrace_ae hu hv f,
      Lp.coeFn_add (L.1 f) (integralKernelOp vol weighted hWeighted f),
      KernelSections.kernel_section_memLp vol hWeighted] with x hx hweight hL hadd hsection
    change (T f) x = (L.1 f + integralKernelOp vol weighted hWeighted f) x
    rw [hadd, hx]
    change (∫ y, tailKernel 1 r J (x, y) * f y) =
      (L.1 f) x + (integralKernelOp vol weighted hWeighted f) x
    change (L.1 f) x = _ at hL
    rw [hL, hweight, ← integral_const_mul, ← integral_add]
    · apply integral_congr_ae
      refine .of_forall fun y => ?_
      dsimp only
      rw [hpoint, add_mul, mul_assoc]
    · exact (hv.integrable_mul (Lp.memLp f)).const_mul _
    · exact hsection.integrable_mul (Lp.memLp f)
  let D := W - L
  let E := TraceClass.ofOperator (1 * M.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe M))
  let F := TraceClass.ofOperator (A * D.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe D))
  have hD : D = E + F := by
    apply Subtype.ext
    change T - L.1 = (1 * M.1 * B) + (A * (T - L.1) * B)
    rw [one_mul, ← hAL, mul_sub, sub_mul]
    calc
      T - L.1 = A * T * B := sub_eq_iff_eq_add'.2 hTL
      _ = A * L.1 * B + (A * T * B - A * L.1 * B) := by abel
  have hE : ‖E‖ ≤ ‖M‖ := by
    rw [TraceClass.norm_eq_traceNorm E]
    calc
      _ ≤ ‖(1 : Line →L[ℂ] Line)‖ * ‖M‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm M]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe M) _
      _ ≤ ‖M‖ := by
        have h₁ : ‖(1 : Line →L[ℂ] Line)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        simpa only [one_mul, mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg M)) hB (norm_nonneg B)
          (by positivity : 0 ≤ (1 : ℝ) * ‖M‖)
  have hF : ‖F‖ ≤ r * ‖D‖ := by
    rw [TraceClass.norm_eq_traceNorm F]
    calc
      _ ≤ ‖A‖ * ‖D‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm D]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe D) _
      _ ≤ r * ‖D‖ := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg D))
          hB (norm_nonneg B) (mul_nonneg hr (norm_nonneg D))
  have hbound : ‖D‖ ≤ ‖M‖ / (1 - r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
    have h := (norm_add_le E F).trans (add_le_add hE hF)
    rw [← hD] at h
    linarith only [h]
  have hMnorm : ‖M‖ = Real.sqrt (r * θ) * r / Real.sqrt 3 := by
    dsimp [M]
    rw [rankOneTrace_norm, hnw, hnv, Real.sqrt_mul hr, Real.sqrt_div (by positivity),
      show r ^ 3 = r * r ^ 2 by ring, Real.sqrt_mul hr, Real.sqrt_sq hr]
    ring
  have hp : MemLp (fun y => inputFactor J y * b y) 2 vol := hv.mul hb
  let R := rankOneTrace (hw.toLp _) (hp.star.toLp _)
  have hER : E = R := by
    apply Subtype.ext
    change 1 * M.1 * B = R.1
    rw [one_mul]
    ext1 f
    apply Lp.ext
    filter_upwards [rankOneTrace_ae hw hv (B f), rankOneTrace_ae hw hp f] with x hM hR
    change (M.1 (B f)) x = (R.1 f) x
    rw [hM, hR]
    congr 1
    apply integral_congr_ae
    filter_upwards [mulOp_ae vol b hb f] with y hy
    rw [hy, mul_assoc]
  refine ⟨hK, hT, hu, hw, hv, hp, ?_⟩
  change ‖W - (L + R)‖ ≤ _
  have heq : W - (L + R) = F := by
    rw [← hER]
    rw [← sub_sub, show W - L = D from rfl, hD, add_sub_cancel_left]
  rw [heq]
  calc
    ‖F‖ ≤ r * ‖D‖ := hF
    _ ≤ r * (‖M‖ / (1 - r)) := mul_le_mul_of_nonneg_left hbound hr
    _ = _ := by
      rw [hMnorm, div_div, ← mul_div_assoc]
      congr 1
      ring

private theorem output_row_inner {r : ℝ} (hr : 0 ≤ r)
    (hu : MemLp (rowConstant r) 2 vol) (hw : MemLp (rowCoordinate r) 2 vol) :
    ⟪hu.toLp _, hw.toLp _⟫_ℂ = Complex.I * (↑(r ^ 2 / 2 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, (Ioo 0 r).indicator (fun x : ℝ => Complex.I * (x : ℂ)) x := by
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply]
      by_cases h : x ∈ Ioo (0 : ℝ) r <;> simp [rowConstant, rowCoordinate, h]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, integral_const_mul,
        integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr, integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero]

private theorem actual_rows_traceNorm_sq {r : ℝ} (hr : 0 < r)
    (hu : MemLp (rowConstant r) 2 vol) (hw : MemLp (rowCoordinate r) 2 vol)
    (q p : Line) :
    let p₁ := (-Complex.I) • p
    ‖rankOneTrace (hu.toLp _) q + rankOneTrace (hw.toLp _) p‖ ^ 2 =
      r * ‖q‖ ^ 2 + r ^ 2 * (⟪q, p₁⟫_ℂ).re + r ^ 3 / 3 * ‖p₁‖ ^ 2 +
        2 * Real.sqrt (r ^ 4 / 12 * (‖q‖ ^ 2 * ‖p₁‖ ^ 2 - ‖⟪q, p₁⟫_ℂ‖ ^ 2)) := by
  let u : Line := hu.toLp _
  let w : Line := hw.toLp _
  let z : Line := (-Complex.I) • w - (↑(r / 2) : ℂ) • u
  let a : ℝ := Real.sqrt r
  let c : ℝ := a * r / Real.sqrt 12
  have ha : 0 < a := Real.sqrt_pos.2 hr
  have hc : 0 < c := by dsimp [c]; positivity
  have ha₂ : a ^ 2 = r := Real.sq_sqrt hr.le
  have hc₂ : c ^ 2 = r ^ 3 / 12 := by
    dsimp [c]
    rw [div_pow, mul_pow, ha₂, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    ring
  have huu : ⟪u, u⟫_ℂ = (r : ℂ) := by
    obtain ⟨_, h⟩ := rowConstant_norm hr.le
    rw [inner_self_eq_norm_sq_to_K]
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    change (↑(‖u‖ ^ 2) : ℂ) = _
    rw [show ‖u‖ = a from h, ha₂]
  have hww : ⟪w, w⟫_ℂ = (↑(r ^ 3 / 3 : ℝ) : ℂ) := by
    obtain ⟨_, h⟩ := rowCoordinate_norm hr.le
    rw [inner_self_eq_norm_sq_to_K]
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    change (↑(‖w‖ ^ 2) : ℂ) = _
    rw [show ‖w‖ = Real.sqrt (r ^ 3 / 3) from h, Real.sq_sqrt (by positivity)]
  have huw : ⟪u, w⟫_ℂ = Complex.I * (↑(r ^ 2 / 2 : ℝ) : ℂ) := output_row_inner hr.le hu hw
  have hwu : ⟪w, u⟫_ℂ = -(Complex.I * (↑(r ^ 2 / 2 : ℝ) : ℂ)) := by
    have h := congrArg (starRingEnd ℂ) huw
    simpa only [inner_conj_symm, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] using h
  have huz : ⟪u, z⟫_ℂ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, huu, huw]
    push_cast
    linear_combination -(r : ℂ) ^ 2 / 2 * Complex.I_sq
  have hzz : ⟪z, z⟫_ℂ = (↑(r ^ 3 / 12 : ℝ) : ℂ) := by
    simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      huu, hww, huw, hwu, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    push_cast
    linear_combination (r : ℂ) ^ 3 / 6 * Complex.I_sq
  let rows : Fin 2 → Line := ![((a : ℂ)⁻¹) • u, ((c : ℂ)⁻¹) • z]
  have hau : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcu : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h₀ : rows 0 = ((a : ℂ)⁻¹) • u := rfl
  have h₁ : rows 1 = ((c : ℂ)⁻¹) • z := rfl
  have h00 : ⟪rows 0, rows 0⟫_ℂ = 1 := by
    simp only [h₀, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, huu]
    rw [← ha₂, Complex.ofReal_pow]
    field_simp
  have h11 : ⟪rows 1, rows 1⟫_ℂ = 1 := by
    simp only [h₁, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hzz]
    rw [← hc₂, Complex.ofReal_pow]
    field_simp
  have h01 : ⟪rows 0, rows 1⟫_ℂ = 0 := by simp [h₀, h₁, inner_smul_left, inner_smul_right, huz]
  have h10 : ⟪rows 1, rows 0⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have hrows : Orthonormal ℂ rows := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | simpa using h00
      | simpa using h01
      | simpa using h10
      | simpa using h11
  let p₁ : Line := (-Complex.I) • p
  have eq :
      rankOneTrace (rows 0) ((a : ℂ) • q + (↑(a * r / 2) : ℂ) • p₁) +
        rankOneTrace (rows 1) ((c : ℂ) • p₁) =
      rankOneTrace u q + rankOneTrace w p := by
    apply Subtype.ext
    ext1 f
    change
      rankOne ℂ (rows 0) ((a : ℂ) • q + (↑(a * r / 2) : ℂ) • p₁) f +
        rankOne ℂ (rows 1) ((c : ℂ) • p₁) f = rankOne ℂ u q f + rankOne ℂ w p f
    simp only [h₀, h₁, rankOne_apply, z, p₁, inner_add_left, inner_smul_left,
      Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]
    match_scalars
    · push_cast
      field_simp [hau, hcu] <;> ring
    · field_simp [hcu]
      linear_combination -⟪p, f⟫_ℂ * Complex.I_sq
  dsimp only
  rw [← eq]
  exact cauchy_centered_rows_traceNorm_sq rows hrows q p₁ hr.le

open scoped Topology

private def weight (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

private def squarePrimitive (x : ℝ) : ℝ := (Real.arctan x + x * weight x) / 2
private def mixedPrimitive (x : ℝ) : ℝ := (weight x - 1) / 2

private theorem hasDerivAt_weight (x : ℝ) :
    HasDerivAt weight (-(2 * x) * weight x ^ 2) x := by
  have hx : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).inv hx
  convert h using 1
  all_goals try rfl
  simp [weight, inv_pow]
  ring

private theorem hasDerivAt_squarePrimitive (x : ℝ) :
    HasDerivAt squarePrimitive (weight x ^ 2) x := by
  have h := ((Real.hasDerivAt_arctan x).add
    ((hasDerivAt_id x).mul (hasDerivAt_weight x))).div_const 2
  convert h using 1
  all_goals try rfl
  simp only [weight, id_eq, one_mul]
  field_simp
  ring

private theorem hasDerivAt_mixedPrimitive (x : ℝ) :
    HasDerivAt mixedPrimitive (-x * weight x ^ 2) x := by
  convert ((hasDerivAt_weight x).sub_const 1).div_const 2 using 1
  · funext y
    unfold mixedPrimitive
    ring
  · ring

private theorem squarePrimitive_trig (x : ℝ) :
    squarePrimitive x = (Real.arctan x + Real.sin (Real.arctan x) *
      Real.cos (Real.arctan x)) / 2 := by
  rw [squarePrimitive, Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one,
    ← sq, Real.sq_sqrt (by positivity)]
  simp only [weight, div_eq_mul_inv]

private theorem mixedPrimitive_trig (x : ℝ) :
    mixedPrimitive x = -Real.sin (Real.arctan x) ^ 2 / 2 := by
  rw [mixedPrimitive, Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity), weight]
  field_simp
  ring

private theorem cauchy_moment_primitives {J : Set ℝ} {θ : ℝ}
    (hJ : (∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) :
    (∫ y in J, weight y) = θ ∧
    (∫ y in J, weight y ^ 2) = (θ + Real.sin θ * Real.cos θ) / 2 ∧
    (∫ y in J, -y * weight y ^ 2) = -Real.sin θ ^ 2 / 2 := by
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_weight x).continuousAt
  have hsq : Continuous (fun x => weight x ^ 2) := hw.pow 2
  have hm : Continuous (fun x => -x * weight x ^ 2) := continuous_id.neg.mul hsq
  have hsq₀ : squarePrimitive 0 = 0 := by simp [squarePrimitive, weight]
  have hm₀ : mixedPrimitive 0 = 0 := by norm_num [mixedPrimitive, weight]
  rcases hJ with ⟨s, hs, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    all_goals rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
    · rw [show weight = (fun x : ℝ => (1 + x ^ 2)⁻¹) from rfl,
        integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_squarePrimitive x)
        (hsq.intervalIntegrable _ _), hsq₀, sub_zero, squarePrimitive_trig]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mixedPrimitive x)
        (hm.intervalIntegrable _ _), hm₀, sub_zero, mixedPrimitive_trig]
  · have hθ := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hsin := (Real.continuous_sin.continuousAt.tendsto).comp hθ
    have hcos := (Real.continuous_cos.continuousAt.tendsto).comp hθ
    have hsqt : Tendsto squarePrimitive atTop
        (𝓝 ((Real.pi / 2 + Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2)) / 2)) := by
      exact ((hθ.add (hsin.mul hcos)).div_const 2).congr fun x => (squarePrimitive_trig x).symm
    have hmt : Tendsto mixedPrimitive atTop (𝓝 (-Real.sin (Real.pi / 2) ^ 2 / 2)) := by
      exact (((hsin.pow 2).neg).div_const 2).congr fun x => (mixedPrimitive_trig x).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [show weight = (fun x : ℝ => (1 + x ^ 2)⁻¹) from rfl,
        integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    · rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hasDerivAt_squarePrimitive x)
        (fun x _ => sq_nonneg (weight x)) hsqt, hsq₀, sub_zero]
    · rw [integral_Ioi_of_hasDerivAt_of_nonpos' (fun x _ => hasDerivAt_mixedPrimitive x)
        (fun x hx => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hx)) (sq_nonneg _))
        hmt, hm₀, sub_zero]

private theorem rank_two_linearization {r a k b : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (ha : 0 ≤ a)
    (hk : |k| ≤ 1 / 2) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 3)
    (hsq : a ^ 2 = 1 + r * k + r ^ 2 * b) :
    |a - 1 - r * (k / 2)| ≤ r ^ 2 := by
  have hδ : |a ^ 2 - 1| ≤ 2 / 3 * r := by
    rw [show a ^ 2 - 1 = r * k + r ^ 2 * b by linarith only [hsq]]
    calc
      _ ≤ |r * k| + |r ^ 2 * b| := abs_add_le _ _
      _ ≤ r * (1 / 2) + r ^ 2 * (1 / 3) := by
        rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg (mul_nonneg (sq_nonneg r) hb)]
        exact add_le_add (mul_le_mul_of_nonneg_left hk hr)
          (mul_le_mul_of_nonneg_left hb₁ (sq_nonneg r))
      _ ≤ _ := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hlin : |a - 1| ≤ 2 / 3 * r := by
    calc
      _ ≤ |a ^ 2 - 1| := by
        rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring, abs_mul,
          abs_of_nonneg (by linarith only [ha] : 0 ≤ a + 1)]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [ha])
      _ ≤ _ := hδ
  have herr : (a - 1) ^ 2 ≤ (2 / 3 * r) ^ 2 := by
    rw [← sq_abs (a - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlin _
  have hidentity : a - 1 - r * (k / 2) = (r ^ 2 * b - (a - 1) ^ 2) / 2 := by
    nlinarith only [hsq]
  rw [hidentity]
  apply abs_le.mpr
  constructor <;> nlinarith only [herr, sq_nonneg r, sq_nonneg (a - 1),
    mul_nonneg (sq_nonneg r) hb, mul_le_mul_of_nonneg_left hb₁ (sq_nonneg r)]

private theorem cauchy_inverse_parts (y : ℝ) :
    ((denom 1 0 y)⁻¹).re = weight y ∧
      ((denom 1 0 y)⁻¹).im = y * weight y ∧
      ‖(denom 1 0 y)⁻¹‖ ^ 2 = weight y := by
  have hsq : Complex.normSq (denom 1 0 y) = 1 + y ^ 2 := by
    simp [Complex.normSq_apply, denom, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, pow_two]
  constructor
  · rw [Complex.inv_re, hsq]
    simp [weight, denom, Complex.sub_re, Complex.mul_re]
  constructor
  · rw [Complex.inv_im, hsq]
    simp [weight, denom, Complex.sub_im, Complex.mul_im,
      div_eq_mul_inv]
  · rw [Complex.sq_norm, map_inv₀, hsq, weight]

private theorem cauchy_input_moments {J : Set ℝ} {θ : ℝ}
    (hJ : (∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2))
    (hq : MemLp (inputFactor J) 2 vol)
    (hp : MemLp (fun y => inputFactor J y * (denom 1 0 y)⁻¹) 2 vol) :
    let q := hq.star.toLp _
    let p := (-Complex.I) • hp.star.toLp _
    ‖q‖ ^ 2 = θ ∧ ‖p‖ ^ 2 = (θ + Real.sin θ * Real.cos θ) / 2 ∧
      (⟪q, p⟫_ℂ).re = -Real.sin θ ^ 2 / 2 ∧ (⟪q, p⟫_ℂ).im = -‖p‖ ^ 2 := by
  obtain ⟨hB, hD, hZ⟩ := cauchy_moment_primitives hJ
  have hm : MeasurableSet J := by
    rcases hJ with ⟨s, _, rfl, _⟩ | ⟨rfl, _⟩
    · exact measurableSet_Ioo
    · exact measurableSet_Ioi
  let b : ℝ → ℂ := fun y => (denom 1 0 y)⁻¹
  let k : ℝ → ℂ := fun y => inputFactor J y * b y
  let z : ℝ → ℂ := fun y => (-Complex.I) * (inputFactor J y * star (k y))
  have hzi : Integrable z vol := (hq.integrable_mul hp.star).const_mul _
  have hqpoint (y : ℝ) : ‖inputFactor J y‖ ^ 2 = J.indicator weight y := by
    by_cases hy : y ∈ J
    · simpa only [inputFactor, indicator_of_mem hy] using (cauchy_inverse_parts y).2.2
    · simp [inputFactor, hy]
  have hppoint (y : ℝ) : ‖k y‖ ^ 2 = J.indicator (fun y => weight y ^ 2) y := by
    by_cases hy : y ∈ J
    · rw [show k y = inputFactor J y * (denom 1 0 y)⁻¹ from rfl, norm_mul, mul_pow,
        hqpoint, (cauchy_inverse_parts y).2.2, indicator_of_mem hy, indicator_of_mem hy, pow_two]
    · simp [k, inputFactor, hy]
  have hzpoint (y : ℝ) : z y = J.indicator (fun y =>
      (((-y * weight y ^ 2) : ℝ) : ℂ) - Complex.I * (↑(weight y ^ 2) : ℂ)) y := by
    by_cases hy : y ∈ J
    · obtain ⟨hbr, hbi, hbn⟩ := cauchy_inverse_parts y
      change (b y).re = _ at hbr
      change (b y).im = _ at hbi
      have hc : b y * star (b y) = (weight y : ℂ) := by
        change b y * starRingEnd ℂ (b y) = _
        rw [Complex.mul_conj, ← Complex.sq_norm]
        exact_mod_cast hbn
      have hzz : z y = (-Complex.I) * ((weight y : ℂ) * star (b y)) := by
        simp only [z, k, inputFactor, indicator_of_mem hy, ← show b y = (denom 1 0 y)⁻¹ from rfl,
          star_mul]
        rw [← mul_assoc (b y), hc]
      rw [hzz, indicator_of_mem hy]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hbr, hbi] <;> ring
    · simp [z, k, inputFactor, hy]
  dsimp only
  have hqn : ‖hq.star.toLp _‖ ^ 2 = θ := by
    rw [KernelSections.section_norm vol hq]
    simp_rw [hqpoint]
    rwa [integral_indicator hm]
  have hpn : ‖(-Complex.I) • hp.star.toLp _‖ ^ 2 =
      (θ + Real.sin θ * Real.cos θ) / 2 := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, KernelSections.section_norm vol hp]
    change (∫ y, ‖k y‖ ^ 2) = _
    simp_rw [hppoint]
    rwa [integral_indicator hm]
  have hin : ⟪hq.star.toLp _, (-Complex.I) • hp.star.toLp _⟫_ℂ = ∫ y, z y := by
    rw [inner_smul_right, KernelSections.section_inner vol hq]
    change (-Complex.I) * (∫ y, inputFactor J y * (hp.star.toLp _) y) = _
    rw [← integral_const_mul (-Complex.I)]
    apply integral_congr_ae
    filter_upwards [hp.star.coeFn_toLp] with y hy
    change (-Complex.I) * (inputFactor J y * (hp.star.toLp _) y) = _
    rw [hy]
    rfl
  refine ⟨hqn, hpn, ?_, ?_⟩
  · rw [hin]
    change RCLike.re (∫ y, z y) = _
    rw [← integral_re hzi, ← hZ, ← integral_indicator hm]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change (z y).re = _
    rw [hzpoint]
    by_cases hy : y ∈ J <;>
      simp [hy, Complex.sub_re, Complex.mul_re, -Complex.ofReal_pow]
  · rw [hin, hpn, ← hD]
    change RCLike.im (∫ y, z y) = _
    rw [← integral_im hzi, ← integral_neg, ← integral_indicator hm]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change (z y).im = _
    rw [hzpoint]
    by_cases hy : y ∈ J <;>
      simp [hy, Complex.sub_im, Complex.mul_im, -Complex.ofReal_pow]

private theorem cauchy_gram_discriminant (θ : ℝ) (Z : ℂ)
    (hre : Z.re = -Real.sin θ ^ 2 / 2)
    (him : Z.im = -((θ + Real.sin θ * Real.cos θ) / 2)) :
    θ * ((θ + Real.sin θ * Real.cos θ) / 2) - ‖Z‖ ^ 2 =
      (θ ^ 2 - Real.sin θ ^ 2) / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  linear_combination -(Real.sin θ ^ 2 / 4) * Real.sin_sq_add_cos_sq θ

/-- For a positive thin width at most one half, the full trace norm of the normalized
Cauchy corner has a uniform first relative correction in both longer-side regimes. -/
theorem cauchy_corner_thin_correction (r : ℝ) (J : Set ℝ) (θ : ℝ)
    (hr : 0 < r) (hr₁ : r ≤ 1 / 2)
    (hJ : (∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
          Real.sqrt (r * θ) - 1 -
          r * ((-Real.sin θ ^ 2 + Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ))|
        ≤ 4 * r ^ 2 := by
  have hdata : MeasurableSet J ∧ J ⊆ Ioi 0 ∧ 0 < θ ∧ θ ≤ Real.pi / 2 ∧
      ((∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
        (J = Ioi 0 ∧ θ = Real.pi / 2)) := by
    rcases hJ with ⟨s, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨measurableSet_Ioo, fun _ h => h.1, Real.arctan_pos.mpr (hr.trans_le hrs),
        (Real.arctan_lt_pi_div_two s).le, Or.inl ⟨s, hr.le.trans hrs, rfl, rfl⟩⟩
    · exact ⟨measurableSet_Ioi, Subset.rfl, by positivity, le_rfl, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨hm, hsub, hθ, hθ₁, hend⟩ := hdata
  obtain ⟨hK, hT, hu, hw, hq, hp, hrem⟩ := thin_rank_two_remainder hr.le
    (hr₁.trans_lt (by norm_num)) hm hsub (cauchy_moment_primitives hend).1
  let q := hq.star.toLp _
  let p := hp.star.toLp _
  let F := rankOneTrace (hu.toLp _) q + rankOneTrace (hw.toLp _) p
  let d := (θ + Real.sin θ * Real.cos θ) / 2
  let x := Real.sin θ ^ 2
  let k := (-x + Real.sqrt ((θ ^ 2 - x) / 3)) / (2 * θ)
  let scale := Real.sqrt (r * θ)
  have hscale : 0 < scale := Real.sqrt_pos.2 (mul_pos hr hθ)
  have hscale₂ : scale ^ 2 = r * θ := Real.sq_sqrt (mul_nonneg hr.le hθ.le)
  obtain ⟨hB, hD, hZre, hZim⟩ := cauchy_input_moments hend hq hp
  have hnorm := actual_rows_traceNorm_sq hr hu hw q p
  change ‖F‖ ^ 2 = _ at hnorm
  rw [hB, hZre, hD, cauchy_gram_discriminant θ _ hZre (hZim.trans (congrArg Neg.neg hD))] at hnorm
  have hsqrt :
      Real.sqrt (r ^ 4 / 12 * ((θ ^ 2 - x) / 4)) =
        r ^ 2 / 4 * Real.sqrt ((θ ^ 2 - x) / 3) := by
    rw [show r ^ 4 / 12 * ((θ ^ 2 - x) / 4) =
        (r ^ 2 / 4) ^ 2 * ((θ ^ 2 - x) / 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hF : (‖F‖ / scale) ^ 2 = 1 + r * k + r ^ 2 * (d / (3 * θ)) := by
    rw [div_pow, hscale₂, hnorm, hsqrt]
    dsimp [k, x, d]
    field_simp [hr.ne', hθ.ne'] <;> ring
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.le
      (hθ₁.trans (by linarith only [Real.pi_pos]))
  have hsθ : Real.sin θ ≤ θ := (Real.sin_lt hθ).le
  have hd : 0 ≤ d := by
    change 0 ≤ (θ + Real.sin θ * Real.cos θ) / 2
    rw [← hD]
    exact sq_nonneg _
  have hd₁ : d ≤ θ := by
    have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hsin
    dsimp [d]
    linarith only [hc, hsθ]
  have hx : x ≤ θ := by
    dsimp [x]
    exact (pow_two (Real.sin θ) ▸
      (mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hsin)).trans (by simpa using hsθ)
  have hs : Real.sqrt ((θ ^ 2 - x) / 3) ≤ θ := by
    exact Real.sqrt_le_iff.mpr ⟨hθ.le, by nlinarith only [sq_nonneg θ, sq_nonneg (Real.sin θ)]⟩
  have hk : |k| ≤ 1 / 2 := by
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2 * θ)).2
      linarith only [hx, Real.sqrt_nonneg ((θ ^ 2 - x) / 3)]
    · apply (div_le_iff₀ (by positivity : 0 < 2 * θ)).2
      linarith only [hs, sq_nonneg (Real.sin θ)]
  have hlin := rank_two_linearization hr.le hr₁
    (div_nonneg (norm_nonneg F) hscale.le) hk (div_nonneg hd (by positivity))
    ((div_le_iff₀ (by positivity : 0 < 3 * θ)).2 (by linarith only [hd₁])) hF
  let T := TraceClass.ofOperator (integralKernelOp vol (tailKernel 1 r J) hK) hT
  have hdiff : |‖T‖ / scale - ‖F‖ / scale| ≤ 2 * r ^ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hscale]
    apply (div_le_iff₀ hscale).2
    refine (abs_norm_sub_norm_le T F).trans (hrem.trans ?_)
    have hroot : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hden : 1 / 2 ≤ Real.sqrt 3 * (1 - r) := by
      simpa using mul_le_mul hroot (by linarith only [hr₁] : 1 / 2 ≤ 1 - r)
        (by norm_num) (Real.sqrt_nonneg _)
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).2
    change scale * r ^ 2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hden (mul_nonneg (by positivity : 0 ≤ 2 * r ^ 2) hscale.le)]
  refine ⟨hK, hT, ?_⟩
  change |‖T‖ / scale - 1 - r * _| ≤ _
  have hcoef : (-Real.sin θ ^ 2 + Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ) =
      k / 2 := by dsimp [k, x]; ring
  rw [hcoef, show ‖T‖ / scale - 1 - r * (k / 2) =
      (‖T‖ / scale - ‖F‖ / scale) + (‖F‖ / scale - 1 - r * (k / 2)) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hdiff, hlin, sq_nonneg r])

/-- The scalar kernel moments in the normalized thin-corner coefficient. -/
theorem cauchy_thin_book_moments {J : Set ℝ} {θ : ℝ}
    (hJ : (∃ s : ℝ, 0 ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) :
    let q (y : ℝ) := (denom 1 0 y)⁻¹
    let p (y : ℝ) := Complex.I * q y ^ 2
    let B := ∫ y in J, ‖q y‖ ^ 2
    let D := ∫ y in J, ‖p y‖ ^ 2
    let Z := ∫ y in J, star (q y) * p y
    B = θ ∧ D = (θ + Real.sin θ * Real.cos θ) / 2 ∧
      Z.re = -Real.sin θ ^ 2 / 2 ∧ Z.im = D ∧
      B * D - ‖Z‖ ^ 2 = (θ ^ 2 - Real.sin θ ^ 2) / 4 ∧
      MemLp q 2 ((vol).restrict J) ∧ MemLp p 2 ((vol).restrict J) ∧
      Integrable (fun y => star (q y) * p y) ((vol).restrict J) := by
  let q (y : ℝ) := (denom 1 0 y)⁻¹
  let p (y : ℝ) := Complex.I * q y ^ 2
  let z (y : ℝ) := star (q y) * p y
  have hm : MeasurableSet J := by
    rcases hJ with ⟨s, _, rfl, _⟩ | ⟨rfl, _⟩
    · exact measurableSet_Ioo
    · exact measurableSet_Ioi
  obtain ⟨hB,hD,hZ⟩ := cauchy_moment_primitives hJ
  have hqnorm (y : ℝ) : ‖q y‖ ^ 2 = weight y := (cauchy_inverse_parts y).2.2
  have hpnorm (y : ℝ) : ‖p y‖ ^ 2 = weight y ^ 2 := by
    dsimp [p]
    rw [norm_mul, Complex.norm_I, one_mul, norm_pow, hqnorm]
  have hg : MemLp q 2 ((vol).restrict J) := by
    have hq : Measurable q := by unfold q denom; fun_prop
    apply (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mpr
    have hw : Integrable weight ((vol).restrict J) :=
      integrable_inv_one_add_sq.integrableOn
    exact hw.congr (Filter.Eventually.of_forall fun y => (hqnorm y).symm)
  have hp : MemLp p 2 ((vol).restrict J) := by
    have hp : Measurable p := by unfold p q denom; fun_prop
    apply hg.norm.mono' hp.aestronglyMeasurable
    filter_upwards with y
    dsimp [p]
    rw [norm_mul,Complex.norm_I,one_mul,norm_pow]
    have hy : ‖q y‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [hqnorm, one_pow]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg y))
    calc
      ‖q y‖ ^ 2 ≤ ‖q y‖ * 1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hy (norm_nonneg (q y))
      _ = ‖q y‖ := mul_one _
  have hi : Integrable z ((vol).restrict J) := hg.star.integrable_mul hp
  have hz (y : ℝ) : z y = (weight y : ℂ) * (Complex.I * q y) := by
    have hk : star (q y) * q y = (weight y : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hqnorm]
    calc
      _ = (star (q y) * q y) * (Complex.I * q y) := by dsimp [z,p]; ring
      _ = _ := by rw [hk]
  have hre (y : ℝ) : (z y).re = -y * weight y ^ 2 := by
    rw [hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, (cauchy_inverse_parts y).2.1]
    ring
  have him (y : ℝ) : (z y).im = weight y ^ 2 := by
    rw [hz, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, (cauchy_inverse_parts y).1]
    ring
  have hB' : (∫ y in J, ‖q y‖ ^ 2) = θ := (integral_congr_ae (.of_forall hqnorm)).trans hB
  have hD' : (∫ y in J, ‖p y‖ ^ 2) = (θ + Real.sin θ * Real.cos θ) / 2 :=
    (integral_congr_ae (.of_forall hpnorm)).trans hD
  let Z := ∫ y in J, z y
  have hRe : Z.re = -Real.sin θ ^ 2 / 2 := by
    change RCLike.re (∫ y in J, z y) = _
    rw [← integral_re hi]
    exact (integral_congr_ae (.of_forall hre)).trans hZ
  have hIm : Z.im = ∫ y in J, ‖p y‖ ^ 2 := by
    change RCLike.im (∫ y in J, z y) = ∫ y in J, ‖p y‖ ^ 2
    rw [← integral_im hi]
    exact (integral_congr_ae (.of_forall him)).trans
      (integral_congr_ae (.of_forall fun y => (hpnorm y).symm))
  refine ⟨hB', hD', hRe, hIm, ?_, hg, hp, hi⟩
  rw [hB', hD']
  simpa only [Complex.norm_conj] using cauchy_gram_discriminant θ (starRingEnd ℂ Z)
    ((Complex.conj_re Z).trans hRe) (by rw [Complex.conj_im, hIm, hD'])


namespace Moments

export CauchyCornerThinCorrection (cauchy_input_moments)

end Moments

namespace Rows

export CauchyCornerThinCorrection (actual_rows_traceNorm_sq)

end Rows

end D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
