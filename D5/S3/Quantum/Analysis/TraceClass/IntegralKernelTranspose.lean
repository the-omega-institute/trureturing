/- GID: D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transposition preserves the trace norm of a square-integrable kernel. -/

import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.Dilation
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS

/-!
Omega original.

Pointwise conjugation of the adjoint transposes an integral kernel. The
antiunitary carries the absolute value and the Hilbert basis together, so the
trace-class sum is preserved.
-/

open Complex Filter MeasureTheory Measure NullConeGravity TraceClass
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace lp

namespace D5.S3.Quantum.Analysis.TraceClass.IntegralKernelTranspose
noncomputable section

section Antiunitary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
variable (hInner : ∀ x y : H, ⟪J x, J y⟫_ℂ = star ⟪x,y⟫_ℂ)

private def conjugateBasis {ι : Type*} (b : HilbertBasis ι ℂ H) : HilbertBasis ι ℂ H :=
  HilbertBasis.ofRepr {
    toFun := fun x => star (b.repr (J x))
    invFun := fun y => J (b.repr.symm (star y))
    left_inv := fun x => by simp [hJ x]
    right_inv := fun y => by simp [hJ _]
    map_add' := fun x y => by simp
    map_smul' := fun c x => by
      change star (b.repr (J (c • x))) = c • star (b.repr (J x))
      rw [map_smulₛₗ, map_smul, star_smul]
      simp
    norm_map' := fun x => by simp
  }

omit [CompleteSpace H] in
private theorem conjugateBasis_apply {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    conjugateBasis J hJ b i = J (b i) := by
  classical
  have hsingle : star (lp.single 2 i (1 : ℂ) (E := fun _ : ι => ℂ)) = lp.single 2 i (1 : ℂ) (E := fun _ : ι => ℂ) := by
    apply lp.ext
    funext j
    by_cases hj : j = i <;> simp [lp.star_apply, lp.single_apply, hj]
  rw [← (conjugateBasis J hJ b).repr_symm_single, ← b.repr_symm_single]
  change J (b.repr.symm (star (lp.single 2 i (1 : ℂ) (E := fun _ : ι => ℂ)))) = _
  rw [hsingle]

/-- Conjugate a bounded operator by an antiunitary involution. -/
private def conjugateOperator (T : H →L[ℂ] H) : H →L[ℂ] H :=
  J.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp J.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
private theorem conjugateOperator_apply (T : H →L[ℂ] H) (x : H) :
    conjugateOperator J T x = J (T (J x)) := rfl

include hJ in
omit [CompleteSpace H] in
private theorem conjugateOperator_mul (T S : H →L[ℂ] H) :
    conjugateOperator J (T*S) = conjugateOperator J T * conjugateOperator J S := by
  ext1 x
  change J (T (S (J x))) =
    J (T (J (J (S (J x)))))
  rw [hJ]

include hJ hInner in
private theorem conjugateOperator_star (T : H →L[ℂ] H) :
    conjugateOperator J (star T) = star (conjugateOperator J T) := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [conjugateOperator_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    conjugateOperator_apply]
  calc
    _ = star ⟪J y, T.adjoint (J x)⟫_ℂ := by
      rw [← hInner, hJ y]
    _ = star ⟪T (J y), J x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [← hInner, hJ x]

include hJ hInner in
omit [CompleteSpace H] in
private theorem conjugateOperator_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ conjugateOperator J T := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  have hp := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro x
  rw [conjugateOperator_apply, show x = J (J x) from (hJ x).symm,
    hInner, hJ x]
  obtain ⟨hreal, hnon⟩ := hp (J x)
  have hr : (star ⟪T (J x), J x⟫_ℂ).re =
      (⟪T (J x), J x⟫_ℂ).re := Complex.conj_re _
  change (((star ⟪T (J x), J x⟫_ℂ).re : ℝ) : ℂ) =
    star ⟪T (J x), J x⟫_ℂ ∧
    0 ≤ (star ⟪T (J x), J x⟫_ℂ).re
  rw [hr]
  exact ⟨by rw [← hreal]; simp, hnon⟩

include hJ hInner in
private theorem conjugateOperator_abs (T : H →L[ℂ] H) :
    CFC.abs (conjugateOperator J T) = conjugateOperator J (CFC.abs T) := by
  change CFC.sqrt (star (conjugateOperator J T) * conjugateOperator J T) = _
  apply CFC.sqrt_unique _ (conjugateOperator_nonneg J hJ hInner (CFC.abs_nonneg T))
  rw [← conjugateOperator_mul J hJ, CFC.abs_mul_abs, conjugateOperator_mul J hJ, conjugateOperator_star J hJ hInner]

include hJ hInner in
/-- Complex conjugation of the operator preserves its trace class and trace norm. -/
private theorem conjugateOperator_traceNorm {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ∃ h : IsTraceClass (conjugateOperator J T),
      traceNorm (conjugateOperator J T) h = traceNorm T hT := by
  have hCopy := hT
  obtain ⟨w, b, hb⟩ := hCopy
  let b' := conjugateBasis J hJ b
  have hs (i : w) : (⟪b' i, CFC.abs (conjugateOperator J T) (b' i)⟫_ℂ).re =
      (⟪b i, CFC.abs T (b i)⟫_ℂ).re := by
    rw [show b' i = J (b i) from conjugateBasis_apply J hJ b i,
      conjugateOperator_abs J hJ hInner, conjugateOperator_apply, hJ,
      hInner, Complex.star_def, Complex.conj_re]
  have hs' : IsTraceClass (conjugateOperator J T) := ⟨w, b', by simpa only [hs] using hb⟩
  refine ⟨hs', ?_⟩
  rw [traceNorm_eq_of_hilbertBasis hs' b', traceNorm_eq_of_hilbertBasis hT b]
  simp only [hs]

end Antiunitary

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private def scalarConj : ℂ →L⋆[ℂ] ℂ :=
  (starRingEnd ℂ).toSemilinearMap.mkContinuous 1 (fun z => by simp)

private def lpConjLinear : Lp ℂ 2 μ →ₗ⋆[ℂ] Lp ℂ 2 μ := scalarConj.compLpₗ 2 μ

private theorem lpConjLinear_ae (f : Lp ℂ 2 μ) :
    (lpConjLinear μ f : X → ℂ) =ᵐ[μ] fun x => star (f x) := by
  exact scalarConj.coeFn_compLp f

private theorem lpConjLinear_involution : Function.Involutive (lpConjLinear μ) := by
  intro f
  apply Lp.ext
  filter_upwards [lpConjLinear_ae μ (lpConjLinear μ f), lpConjLinear_ae μ f] with x hx hy
  rw [hx, hy, star_star]

private theorem scalarConj_norm_le : ‖scalarConj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp [scalarConj])

/-- Pointwise conjugation as an antiunitary map on complex L². -/
private def lpConj : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toLinearEquiv := LinearEquiv.ofInvolutive (lpConjLinear μ) (lpConjLinear_involution μ)
  norm_map' f := by
    have hn (u : Lp ℂ 2 μ) : ‖lpConjLinear μ u‖ ≤ ‖u‖ := by
      change ‖scalarConj.compLp u‖ ≤ ‖u‖
      exact (scalarConj.norm_compLp_le u).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right scalarConj_norm_le (norm_nonneg u))
    have hr := hn (lpConjLinear μ f)
    rw [lpConjLinear_involution μ f] at hr
    exact le_antisymm (hn f) hr

private theorem lpConj_ae (f : Lp ℂ 2 μ) :
    (lpConj μ f : X → ℂ) =ᵐ[μ] fun x => star (f x) :=
  lpConjLinear_ae μ f

private theorem lpConj_involution : Function.Involutive (lpConj μ) := lpConjLinear_involution μ

private theorem lpConj_inner (f g : Lp ℂ 2 μ) : ⟪lpConj μ f, lpConj μ g⟫_ℂ = star ⟪f,g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  change _ = conj (∫ x : X, ⟪f x, g x⟫_ℂ ∂μ)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [lpConj_ae μ f, lpConj_ae μ g] with x hf hg
  rw [hf,hg]
  simp [RCLike.inner_apply, mul_comm]

variable [SFinite μ]

private theorem transpose_kernel_eq_conjugate_adjoint {K : X × X → ℂ}
    (hK : MemLp K 2 (μ.prod μ))
    (hKt : MemLp (K ∘ Prod.swap) 2 (μ.prod μ)) :
    conjugateOperator (lpConj μ) (star (integralKernelOp μ K hK)) =
      integralKernelOp μ (K ∘ Prod.swap) hKt := by
  let K' (p : X × X) := conj (K p.swap)
  let T := integralKernelOp μ K hK
  have hK' : MemLp K' 2 (μ.prod μ) := KernelSections.memLp_conj_swap μ hK
  have hstar : star T = integralKernelOp μ K' hK' :=
    integralKernelOp_adjoint μ K hK
  change conjugateOperator (lpConj μ) (star T) = _
  rw [hstar]
  ext1 f
  apply Lp.ext
  change (lpConj μ (integralKernelOp μ K' hK' (lpConj μ f)) : X → ℂ)
    =ᵐ[μ] (integralKernelOp μ (K ∘ Prod.swap) hKt f : X → ℂ)
  filter_upwards [lpConj_ae μ (integralKernelOp μ K' hK' (lpConj μ f)),
    integralKernelOp_ae μ K' hK' (lpConj μ f),
    integralKernelOp_ae μ (K ∘ Prod.swap) hKt f] with x hx hxs hxt
  rw [hx, hxs, hxt, Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [lpConj_ae μ f] with y hy
  rw [hy]
  simp [K']

/-- Transposition of a square-integrable kernel preserves the full trace norm. -/
theorem integralKernelOp_transpose_traceNorm {K : X × X → ℂ}
    (hK : MemLp K 2 (μ.prod μ))
    (hT : IsTraceClass (integralKernelOp μ K hK)) :
    ∃ (hKt : MemLp (K ∘ Prod.swap) 2 (μ.prod μ))
      (hTt : IsTraceClass (integralKernelOp μ (K ∘ Prod.swap) hKt)),
      traceNorm (integralKernelOp μ (K ∘ Prod.swap) hKt) hTt =
        traceNorm (integralKernelOp μ K hK) hT := by
  let T := integralKernelOp μ K hK
  have hKt : MemLp (K ∘ Prod.swap) 2 (μ.prod μ) := hK.comp_measurePreserving measurePreserving_swap
  let S := integralKernelOp μ (K ∘ Prod.swap) hKt
  have hstar : IsTraceClass (star T) := isTraceClass_star hT
  obtain ⟨hC,hEq⟩ := conjugateOperator_traceNorm (lpConj μ) (lpConj_involution μ) (lpConj_inner μ) hstar
  have htransport : conjugateOperator (lpConj μ) (star T) = S :=
    transpose_kernel_eq_conjugate_adjoint μ hK hKt
  have hS : IsTraceClass S := htransport ▸ hC
  refine ⟨hKt, hS, ?_⟩
  exact ((traceNorm_transport htransport hC).symm.trans hEq).trans (D5.S3.Quantum.Analysis.TraceClass.Dilation.traceNorm_star_eq hT)


end
end D5.S3.Quantum.Analysis.TraceClass.IntegralKernelTranspose
