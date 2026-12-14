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
import D5.S3.Quantum.Analysis.NullConeGravity.CCRConjugation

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

private def realConjugation : RealConjugation H where
  toLinearIsometryEquiv :=
    { toFun := J
      invFun := J
      left_inv := hJ
      right_inv := hJ
      map_add' := map_add J
      map_smul' := by
        intro r x
        change J ((r : ℂ) • x) = (r : ℂ) • J x
        rw [map_smulₛₗ]
        simp
      norm_map' := J.norm_map }
  involutive := hJ
  map_complex_smul := by
    intro c x
    exact map_smulₛₗ J c x

private theorem conjOp_abs (Γ : RealConjugation H) (T : H →L[ℂ] H) :
    CFC.abs (conjOp Γ T) = conjOp Γ (CFC.abs T) := by
  change CFC.sqrt (star (conjOp Γ T) * conjOp Γ T) = _
  apply CFC.sqrt_unique _ (conjOp_nonneg Γ _ (CFC.abs_nonneg T))
  rw [ContinuousLinearMap.mul_def, ← conjOp_comp, ← ContinuousLinearMap.mul_def,
    CFC.abs_mul_abs]
  change conjOp Γ (T.adjoint.comp T) = (conjOp Γ T).adjoint.comp (conjOp Γ T)
  rw [conjOp_comp, conjOp_adjoint]

/-- Complex conjugation of the operator preserves its trace class and trace norm. -/
private theorem conjOp_traceNorm {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ∃ h : IsTraceClass (conjOp (realConjugation J hJ) T),
      traceNorm (conjOp (realConjugation J hJ) T) h = traceNorm T hT := by
  have hCopy := hT
  obtain ⟨w, b, hb⟩ := hCopy
  let b' := conjugateBasis J hJ b
  let Γ := realConjugation J hJ
  have hs (i : w) : (⟪b' i, CFC.abs (conjOp Γ T) (b' i)⟫_ℂ).re =
      (⟪b i, CFC.abs T (b i)⟫_ℂ).re := by
    rw [show b' i = J (b i) from conjugateBasis_apply J hJ b i,
      conjOp_abs, conjOp_apply]
    change (⟪J (b i), J (CFC.abs T (J (J (b i))))⟫_ℂ).re = _
    rw [hJ]
    have h := conj_inner Γ (b i) (CFC.abs T (b i))
    exact (congrArg Complex.re h).trans (Complex.conj_re _)
  have hs' : IsTraceClass (conjOp Γ T) := ⟨w, b', by simpa only [hs] using hb⟩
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

/-- The real conjugation structure given by pointwise conjugation on complex L². -/
def lpConjugation : RealConjugation (Lp ℂ 2 μ) :=
  realConjugation (lpConj μ) (lpConj_involution μ)

variable [SFinite μ]

private theorem transpose_kernel_eq_conjugate_adjoint {K : X × X → ℂ}
    (hK : MemLp K 2 (μ.prod μ))
    (hKt : MemLp (K ∘ Prod.swap) 2 (μ.prod μ)) :
    conjOp (lpConjugation μ) (star (integralKernelOp μ K hK)) =
      integralKernelOp μ (K ∘ Prod.swap) hKt := by
  let K' (p : X × X) := conj (K p.swap)
  let T := integralKernelOp μ K hK
  have hK' : MemLp K' 2 (μ.prod μ) := KernelSections.memLp_conj_swap μ hK
  have hstar : star T = integralKernelOp μ K' hK' :=
    integralKernelOp_adjoint μ K hK
  change conjOp (lpConjugation μ) (star T) = _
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

private theorem transpose_traceNorm_of_traceClass {K : X × X → ℂ}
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
  obtain ⟨hC,hEq⟩ := conjOp_traceNorm (lpConj μ) (lpConj_involution μ) hstar
  have htransport : conjOp (lpConjugation μ) (star T) = S :=
    transpose_kernel_eq_conjugate_adjoint μ hK hKt
  have hS : IsTraceClass S := htransport ▸ hC
  refine ⟨hKt, hS, ?_⟩
  exact ((traceNorm_transport htransport hC).symm.trans hEq).trans (D5.S3.Quantum.Analysis.TraceClass.Dilation.traceNorm_star_eq hT)


/-- Transposition is the conjugated adjoint. It preserves trace class in both
directions and preserves the full trace norm when the operators are trace class. -/
theorem integralKernelOp_transpose_traceNorm {K : X × X → ℂ}
    (hK : MemLp K 2 (μ.prod μ)) :
    ∃ hKt : MemLp (K ∘ Prod.swap) 2 (μ.prod μ),
      let T := integralKernelOp μ K hK
      let S := integralKernelOp μ (K ∘ Prod.swap) hKt
      S = conjOp (lpConjugation μ) (star T) ∧
        (IsTraceClass S ↔ IsTraceClass T) ∧
        ∀ (hT : IsTraceClass T) (hS : IsTraceClass S), traceNorm S hS = traceNorm T hT := by
  have hKt := hK.comp_measurePreserving measurePreserving_swap
  refine ⟨hKt, (transpose_kernel_eq_conjugate_adjoint μ hK hKt).symm, ⟨?_, ?_⟩, ?_⟩
  · intro hS
    obtain ⟨_, hT, _⟩ := transpose_traceNorm_of_traceClass μ hKt hS
    simpa only [Function.comp_def, Prod.swap_swap] using hT
  · intro hT
    obtain ⟨_, hS, _⟩ := transpose_traceNorm_of_traceClass μ hK hT
    exact hS
  · intro hT _
    obtain ⟨_, _, hEq⟩ := transpose_traceNorm_of_traceClass μ hK hT
    exact hEq


end
end D5.S3.Quantum.Analysis.TraceClass.IntegralKernelTranspose
