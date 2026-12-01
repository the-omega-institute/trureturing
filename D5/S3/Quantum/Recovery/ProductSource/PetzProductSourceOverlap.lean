/- GID: D5/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProductSource/PetzProductSourceOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common purification factor controls the product-source Petz output. -/

import D5.S3.Quantum.ProcessReconstruction.PureDistance
import D5.S3.Quantum.Information.NMLWMeasuredFidelitySeparation
import D5.S3.Quantum.Recovery.QubitActualResidualGeometry
import D5.S3.Quantum.Recovery.SpectralTransposeRecovery
import D5.S3.Quantum.Recovery.BKMFlagRefinementPetz
import D5.S3.Quantum.Matrix.Tensor.KroneckerSqrt
import D5.S3.Quantum.FixedPointProjection
import Mathlib.Tactic.NoncommRing

/-!
# Product-source overlap for ordinary Petz recovery

The same positive factor purifies the input product state and the ordinary
Petz output. Their overlap gives a trace bound even for a singular input
or joint reference.
-/

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder InnerProductSpace
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open D5.S3.Quantum.FixedPointProjection.Marginal (traceLocalLeft)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_nonneg exists_svd_sqrt_eigenvalues traceNorm_eq_max_re_tr_U)
open D5.S3.Quantum.Information.NMLWMeasuredFidelitySeparation (uhlmann)
open D5.S3.Quantum.Recovery.SpectralTransposeRecovery (spectralInverseSqrt)
open D5.S3.Quantum.Recovery.BKMFlagRefinement (partialTracePetz lift)
open D5.S3.Quantum.Matrix.SpectralPower (mpow)
open D5.S3.Quantum.Recovery.QubitResidualRounding (partialTraceRight_contract)
open D5.S3.Quantum.Matrix.Tensor.KroneckerSqrt (sqrt_kronecker)

namespace D5.S3.Quantum.Recovery.PetzProductSourceOverlap

set_option autoImplicit false
set_option relaxedAutoImplicit false

section Purification

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The overlap of the two explicit matrix purifications controls the trace norm
of the difference of their row-register states. -/
private theorem traceNorm_sq_le_of_factors (X Y : Matrix n n ℂ)
    (hX : (X * Xᴴ).trace = 1) (hY : (Y * Yᴴ).trace = 1) :
    traceNorm (X * Xᴴ - Y * Yᴴ) ^ 2 ≤ 4 * (1 - ‖(Xᴴ * Y).trace‖ ^ 2) := by
  let x : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 (fun p => X p.1 p.2)
  let y : EuclideanSpace ℂ (n × n) := WithLp.toLp 2 (fun p => Y p.1 p.2)
  have hgram (M N : Matrix n n ℂ) :
      (Mᴴ * N).trace = (fun p : n × n => N p.1 p.2) ⬝ᵥ
        star (fun p : n × n => M p.1 p.2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hx : ‖x‖ = 1 := by
    apply UnitaryReconstruction.euclidean_norm_one_of_dot
    rw [dotProduct_comm, ← hgram X X, Matrix.trace_mul_comm Xᴴ X, hX]
  have hy : ‖y‖ = 1 := by
    apply UnitaryReconstruction.euclidean_norm_one_of_dot
    rw [dotProduct_comm, ← hgram Y Y, Matrix.trace_mul_comm Yᴴ Y, hY]
  have hinner : ⟪x, y⟫_ℂ = (Xᴴ * Y).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact (hgram X Y).symm
  have hinner' : ‖⟪y, x⟫_ℂ‖ = ‖(Xᴴ * Y).trace‖ := by
    rw [← hinner]
    exact norm_inner_symm _ _
  let XX := Matrix.vecMulVec (⇑x) (star (⇑x))
  let YY := Matrix.vecMulVec (⇑y) (star (⇑y))
  have hXX : partialTraceRight XX = X * Xᴴ := by
    ext i j
    simp [XX, partialTraceRight, x, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply]
  have hYY : partialTraceRight YY = Y * Yᴴ := by
    ext i j
    simp [YY, partialTraceRight, y, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply]
  have hH : (XX - YY).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.sub
      (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hpt : partialTraceRight (XX - YY) = X * Xᴴ - Y * Yᴴ := by
    ext i j
    change (∑ k, (XX (i,k) (j,k) - YY (i,k) (j,k))) =
      (X * Xᴴ) i j - (Y * Yᴴ) i j
    rw [Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (congrFun (congrFun hXX i) j) (congrFun (congrFun hYY i) j)
  have h := partialTraceRight_contract (XX - YY) hH
  rw [hpt] at h
  have hdist := h.trans (UnitaryReconstruction.traceNorm_pure_sub_le x y hx hy)
  rw [hinner'] at hdist
  have hunit := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hinner, hx, hy, one_mul] at hunit
  have hnonneg : 0 ≤ 1 - ‖(Xᴴ * Y).trace‖ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg ((Xᴴ * Y).trace)) zero_le_one).2 hunit
    linarith
  calc
    _ ≤ (2 * Real.sqrt (1 - ‖(Xᴴ * Y).trace‖ ^ 2)) ^ 2 :=
      (sq_le_sq₀ (traceNorm_nonneg _) (by positivity)).2 hdist
    _ = _ := by rw [mul_pow, Real.sq_sqrt hnonneg]; ring

private theorem exists_row_polar (X : Matrix n n ℂ) :
    ∃ U : Matrix.unitaryGroup n ℂ, X = CFC.sqrt (X * Xᴴ) * U.val := by
  obtain ⟨V, W, hX⟩ := exists_svd_sqrt_eigenvalues X
  let D := Matrix.diagonal (fun i => (Real.sqrt
    ((Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i) : ℂ))
  change X = V.val * D * W.valᴴ at hX
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun _ =>
    Complex.zero_le_real.mpr (Real.sqrt_nonneg _))
  have hv : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  have hw : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.2
  have hVpos := hD.mul_mul_conjTranspose_same V.val
  have hh : (V.val * D * V.valᴴ) * (V.val * D * V.valᴴ) = X * Xᴴ := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD.isHermitian.eq]
    calc
      _ = V.val * (D * (V.valᴴ * V.val) * D) * V.valᴴ := by noncomm_ring
      _ = V.val * (D * (W.valᴴ * W.val) * D) * V.valᴴ := by rw [hv, hw]
      _ = _ := by noncomm_ring
  have hs : V.val * D * V.valᴴ = CFC.sqrt (X * Xᴴ) :=
    (CFC.sqrt_unique hh hVpos.nonneg).symm
  refine ⟨V * star W, ?_⟩
  rw [← hs, hX]
  change V.val * D * W.valᴴ = (V.val * D * V.valᴴ) * (V.val * W.valᴴ)
  calc
    _ = V.val * D * 1 * W.valᴴ := by rw [Matrix.mul_one]
    _ = V.val * D * (V.valᴴ * V.val) * W.valᴴ := by rw [hv]
    _ = _ := by noncomm_ring

private theorem factor_overlap_le_uhlmann (X Y : Matrix n n ℂ) :
    ‖(Xᴴ * Y).trace‖ ≤ uhlmann (X * Xᴴ) (Y * Yᴴ) := by
  obtain ⟨U,hU⟩ := exists_row_polar X
  obtain ⟨V,hV⟩ := exists_row_polar Y
  let A := CFC.sqrt (X * Xᴴ)
  let B := CFC.sqrt (Y * Yᴴ)
  have ha : Aᴴ = A := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have h : (Xᴴ * Y).trace = ((V * star U).val * (A * B)).trace := by
    change X = A * U.val at hU
    change Y = B * V.val at hV
    conv_lhs => rw [hU, hV, Matrix.conjTranspose_mul, ha]
    calc
      _ = (((U.valᴴ * A) * B) * V.val).trace := by simp only [Matrix.mul_assoc]
      _ = (V.val * ((U.valᴴ * A) * B)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        change _ = ((V.val * U.valᴴ) * (A * B)).trace
        simp only [Matrix.mul_assoc]
  change _ ≤ traceNorm (A * B)
  rw [h]
  let R := V * star U
  let z := (R.val * (A * B)).trace
  change ‖z‖ ≤ traceNorm (A * B)
  by_cases hz : z = 0
  · simpa only [hz, norm_zero] using traceNorm_nonneg (A * B)
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  let phase : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)
  have hp : phase * z = (‖z‖ : ℂ) := by
    change (starRingEnd ℂ) z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hn]
  have hphase : star phase * phase = 1 := by
    have hnorm : ‖phase‖ = 1 := by
      change ‖(starRingEnd ℂ) z / (‖z‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
    calc
      star phase * phase = (‖phase‖ : ℂ) ^ 2 := Complex.conj_mul' phase
      _ = 1 := by simp [hnorm]
  let T : Matrix.unitaryGroup n ℂ := ⟨phase • R.val, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_smul, smul_mul_smul_comm, hphase, one_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp R.2⟩
  apply (traceNorm_eq_max_re_tr_U (A * B)).2
  refine ⟨T, ?_⟩
  change ((phase • R.val * (A * B)).trace).re = ‖z‖
  rw [Matrix.smul_mul, Matrix.trace_smul]
  change (phase * z).re = ‖z‖
  rw [hp, Complex.ofReal_re]

private theorem cfc_sqrt_eq (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    cfc Real.sqrt M = CFC.sqrt M := by
  rw [CFC.sqrt_eq_real_sqrt _ hM.nonneg, cfcₙ_eq_cfc]

private theorem cfc_sqrt_sq (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    cfc Real.sqrt M * cfc Real.sqrt M = M := by
  rw [cfc_sqrt_eq M hM, CFC.sqrt_mul_sqrt_self M hM.nonneg]

private theorem root_inverseRoot (M : Matrix n n ℂ) (hM : M.PosDef) :
    cfc Real.sqrt M * spectralInverseSqrt M = 1 ∧
      spectralInverseSqrt M * cfc Real.sqrt M = 1 := by
  have hs (x : ℝ) (hx : x ∈ spectrum ℝ M) : 0 < x := by
    rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hM.eigenvalues_pos i
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hleft : cfc Real.sqrt M * spectralInverseSqrt M = 1 := by
    rw [spectralInverseSqrt, ← cfc_mul _ _ M (hc _) (hc _), ← cfc_one ℝ M]
    apply cfc_congr
    intro x hx
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hs x hx)).ne'
  have hcomm : Commute (cfc Real.sqrt M) (spectralInverseSqrt M) := by
    unfold spectralInverseSqrt
    rw [Commute, SemiconjBy, ← cfc_mul _ _ M (hc _) (hc _), ← cfc_mul _ _ M (hc _) (hc _)]
    congr 1
    funext x
    exact mul_comm _ _
  exact ⟨hleft, hcomm.eq.symm.trans hleft⟩

private theorem inverseRoot_sandwich (M : Matrix n n ℂ) (hM : M.PosDef) :
    spectralInverseSqrt M * M * spectralInverseSqrt M = 1 := by
  obtain ⟨hleft, hright⟩ := root_inverseRoot M hM
  calc
    _ = (spectralInverseSqrt M * cfc Real.sqrt M) *
        (cfc Real.sqrt M * spectralInverseSqrt M) := by
      calc
        _ = spectralInverseSqrt M * (cfc Real.sqrt M * cfc Real.sqrt M) *
            spectralInverseSqrt M := by rw [cfc_sqrt_sq M hM.posSemidef]
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hleft, hright, Matrix.one_mul]

private theorem cfc_adjoint (M : Matrix n n ℂ) (f : ℝ → ℝ) :
    (cfc f M)ᴴ = cfc f M := (cfc_predicate f M : IsSelfAdjoint (cfc f M)).star_eq

end Purification

private theorem inverseRoot_kronecker
    {R E : Type*} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]
    (Q : Matrix R R ℂ) (κ : Matrix E E ℂ) (hQ : Q.PosDef) (hκ : κ.PosDef) :
    spectralInverseSqrt (Q ⊗ₖ κ) = spectralInverseSqrt Q ⊗ₖ spectralInverseSqrt κ := by
  have hs : cfc Real.sqrt (Q ⊗ₖ κ) = cfc Real.sqrt Q ⊗ₖ cfc Real.sqrt κ := by
    rw [cfc_sqrt_eq _ (hQ.kronecker hκ).posSemidef, cfc_sqrt_eq _ hQ.posSemidef,
      cfc_sqrt_eq _ hκ.posSemidef, sqrt_kronecker Q κ hQ.posSemidef hκ.posSemidef]
  have hmul : cfc Real.sqrt (Q ⊗ₖ κ) *
      (spectralInverseSqrt Q ⊗ₖ spectralInverseSqrt κ) = 1 := by
    rw [hs, ← Matrix.mul_kronecker_mul, (root_inverseRoot Q hQ).1,
      (root_inverseRoot κ hκ).1, Matrix.one_kronecker_one]
  calc
    _ = spectralInverseSqrt (Q ⊗ₖ κ) * 1 := (Matrix.mul_one _).symm
    _ = _ := by
      rw [← hmul, ← Matrix.mul_assoc, (root_inverseRoot _ (hQ.kronecker hκ)).2, Matrix.one_mul]

variable {R E : Type*} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

/-- The product-source overlap satisfies the physical squared trace-norm bound. -/
theorem ordinaryPetz_trace_bound (P Q : Matrix R R ℂ) (κ : Matrix E E ℂ)
    (σ : Matrix (R × E) (R × E) ℂ)
    (hP : P.PosSemidef) (hPtr : P.trace = 1)
    (hQ : Q.PosDef) (hκ : κ.PosDef) (hκtr : κ.trace = 1)
    (hσ : σ.PosSemidef) (hQσ : partialTraceRight σ = Q) :
    let τ := P ⊗ₖ κ
    let z := (τ * cfc Real.sqrt σ * spectralInverseSqrt (Q ⊗ₖ κ)).trace
    traceNorm (τ - partialTracePetz σ P) ^ 2 ≤ 4 * (1 - ‖z‖ ^ 2) ∧
      ‖z‖ ≤ uhlmann τ (partialTracePetz σ P) := by
  let τ := P ⊗ₖ κ
  let referenceProduct := Q ⊗ₖ κ
  let A := cfc Real.sqrt referenceProduct
  let J := spectralInverseSqrt referenceProduct
  let B := cfc Real.sqrt σ
  let W := spectralInverseSqrt Q
  let C := W * P * W
  let K := C ⊗ₖ (1 : Matrix E E ℂ)
  let S := cfc Real.sqrt K
  have hWQ : W * Q * W = 1 := inverseRoot_sandwich Q hQ
  have hJ := inverseRoot_kronecker Q κ hQ hκ
  have hAJ : A * J = 1 ∧ J * A = 1 := root_inverseRoot referenceProduct (hQ.kronecker hκ)
  have hK : J * τ * J = K := by
    change (spectralInverseSqrt referenceProduct) * (P ⊗ₖ κ) * (spectralInverseSqrt referenceProduct) = _
    rw [hJ, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      inverseRoot_sandwich κ hκ]
  have hKpos : K.PosSemidef := by
    have hW : Wᴴ = W := cfc_adjoint Q (fun x => (Real.sqrt x)⁻¹)
    have hC : C.PosSemidef := by
      simpa only [C, hW] using hP.conjTranspose_mul_mul_same W
    exact hC.kronecker Matrix.PosSemidef.one
  have hSsq : S * S = K := cfc_sqrt_sq K hKpos
  have hBsq : B * B = σ := cfc_sqrt_sq σ hσ
  have hX : (A * S) * (A * S)ᴴ = τ := by
    rw [Matrix.conjTranspose_mul, show Sᴴ = S from cfc_adjoint K Real.sqrt, show Aᴴ = A from cfc_adjoint referenceProduct Real.sqrt]
    calc
      _ = A * K * A := by rw [← hSsq]; noncomm_ring
      _ = τ := by
        rw [← hK]
        calc
          _ = (A * J) * τ * (J * A) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hAJ.1, hAJ.2, Matrix.one_mul, Matrix.mul_one]
  have hY : (B * S) * (B * S)ᴴ = partialTracePetz σ P := by
    rw [Matrix.conjTranspose_mul, show Sᴴ = S from cfc_adjoint K Real.sqrt, show Bᴴ = B from cfc_adjoint σ Real.sqrt]
    change (B * S) * (S * B) = _
    calc
      _ = B * K * B := by rw [← hSsq]; noncomm_ring
      _ = _ := by
        have hroot : mpow σ (1 / 2) = B := by
          unfold mpow
          apply cfc_congr
          intro x _
          exact (Real.sqrt_eq_rpow x).symm
        have hinv : mpow Q (-(1 / 2)) = W := by
          dsimp [W]
          unfold mpow spectralInverseSqrt
          apply cfc_congr
          intro x hx
          rw [hQ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i, rfl⟩ := hx
          simp [Real.rpow_neg, Real.sqrt_eq_rpow, (hQ.eigenvalues_pos i).le]
        simp only [partialTracePetz, hQσ, hroot, hinv, lift, K, C]
  have htrX : ((A * S) * (A * S)ᴴ).trace = 1 := by
    rw [hX, Matrix.trace_kronecker, hPtr, hκtr, mul_one]
  have htrY : ((B * S) * (B * S)ᴴ).trace = 1 := by
    have hphysical : partialTracePetz σ P = B * K * B := by
      rw [← hY, Matrix.conjTranspose_mul, show Sᴴ = S from cfc_adjoint K Real.sqrt,
        show Bᴴ = B from cfc_adjoint σ Real.sqrt, ← hSsq]
      simp only [Matrix.mul_assoc]
    rw [hY, hphysical]
    calc
      _ = (K * σ).trace := by
        calc
          _ = (B * B * K).trace := Matrix.trace_mul_cycle _ _ _
          _ = _ := by rw [hBsq, Matrix.trace_mul_comm]
      _ = (C * Q).trace := by simp only [K, traceLocalLeft, hQσ]
      _ = P.trace := by
        calc
          _ = (P * (W * Q * W)).trace := by
            unfold C
            calc
              _ = (W * (P * (W * Q))).trace := by simp only [Matrix.mul_assoc]
              _ = ((P * (W * Q)) * W).trace := Matrix.trace_mul_comm _ _
              _ = _ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hWQ, Matrix.mul_one]
      _ = 1 := hPtr
  have hz : (((A * S)ᴴ) * (B * S)).trace = (τ * B * J).trace := by
    rw [Matrix.conjTranspose_mul, show Sᴴ = S from cfc_adjoint K Real.sqrt, show Aᴴ = A from cfc_adjoint referenceProduct Real.sqrt]
    calc
      _ = ((S * A * B) * S).trace := by simp only [Matrix.mul_assoc]
      _ = (S * (S * A * B)).trace := Matrix.trace_mul_comm _ _
      _ = (K * A * B).trace := by
        rw [← hSsq]
        simp only [Matrix.mul_assoc]
      _ = (J * τ * (J * A) * B).trace := by
        rw [← hK]
        simp only [Matrix.mul_assoc]
      _ = (J * (τ * B)).trace := by rw [hAJ.2, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  exact ⟨by simpa only [hX, hY, hz] using traceNorm_sq_le_of_factors (A * S) (B * S) htrX htrY,
    by simpa only [hX, hY, hz] using factor_overlap_le_uhlmann (A * S) (B * S)⟩

end D5.S3.Quantum.Recovery.PetzProductSourceOverlap
