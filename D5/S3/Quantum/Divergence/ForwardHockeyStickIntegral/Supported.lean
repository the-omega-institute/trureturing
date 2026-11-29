/- GID: D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: Supported forward-profile integrals and positive trace-preserving entropy loss. -/

import D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral
import D5.S3.Quantum.Divergence.CanonicalRelativeModularModel
import D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity

/-!
# Forward hockey-stick integrals for supported references

Filling the reference kernel preserves the forward profile and the trace-log pairing.
The changes in the lower integral and the trace correction cancel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral
open D5.S3.Quantum.Divergence.SupportAwareRelativeEntropy
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_sub_orthogonal)
open D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity
  (helstromGapDensity helstromGap helstromGap_eq_forwardProfile_sub)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (density_posSemidef)

namespace D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private theorem rtrace_hermPosPart_sub_psd_of_mul_eq_zero {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.PosSemidef) (hXY : X * Y = 0) :
    rtrace (hermPosPart (hX.sub hY.isHermitian)) = rtrace (hermPosPart hX) := by
  let P := hermPosPart hX
  let N := hermNegPart hX
  let indicator : ℝ → ℝ := fun t => if 0 < t then 1 else 0
  have hfactor : P = specMap hX indicator * X := by
    calc
      P = specMap hX (indicator * id) := by
        unfold P hermPosPart
        congr 1
        funext t
        by_cases ht : 0 < t
        · simp [indicator, ht, _root_.posPart_def, max_eq_left ht.le]
        · simp [indicator, ht, _root_.posPart_def, max_eq_right (le_of_not_gt ht)]
      _ = _ := by rw [specMap_mul, specMap_id]
  have hkill : P * Y = 0 := by
    rw [hfactor, Matrix.mul_assoc, hXY, Matrix.mul_zero]
  have horth : P * (N + Y) = 0 := by
    rw [Matrix.mul_add, show P * N = 0 from hermPosPart_mul_hermNegPart hX, hkill, add_zero]
  have hsplit : P - (N + Y) = X - Y := by
    rw [← sub_sub, show P - N = X from hermPosPart_sub_hermNegPart hX]
  have hn := traceNorm_sub_orthogonal P (N + Y) (hermPosPart_posSemidef hX)
    ((hermNegPart_posSemidef hX).add hY) horth
  rw [hsplit] at hn
  change traceNorm (X - Y) = rtrace P + rtrace (N + Y) at hn
  have ht : rtrace (X - Y) = rtrace P - rtrace (N + Y) := by
    rw [← hsplit, rtrace_sub]
  have hZ := hX.sub hY.isHermitian
  have hnZ := traceNorm_sub_orthogonal (hermPosPart hZ) (hermNegPart hZ)
    (hermPosPart_posSemidef hZ) (hermNegPart_posSemidef hZ) (hermPosPart_mul_hermNegPart hZ)
  rw [hermPosPart_sub_hermNegPart hZ] at hnZ
  change traceNorm (X - Y) = rtrace (hermPosPart hZ) + rtrace (hermNegPart hZ) at hnZ
  linarith only [hn, ht, hnZ, rtrace_sub_decomp hZ]

/-- The forward integrals for a positive pair whose numerator vanishes on the
reference kernel. The reference may be singular, including the zero matrix. -/
theorem integral_forwardProfile_eq_umegaki_of_support {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0) :
    let E := forwardProfile hA.isHermitian hB.isHermitian
    IntegrableOn (fun s => (E s - rtrace (A - s • B)) / s) (Ioo 0 1) ∧
    IntegrableOn (fun s => E s / s) (Ioi 1) ∧
    (A * (CFC.log A - cfc Real.log B)).trace.re =
      (∫ s in Ioo (0 : ℝ) 1, (E s - rtrace (A - s • B)) / s) +
      (∫ s in Ioi (1 : ℝ), E s / s) + rtrace (A - B) := by
  classical
  dsimp only
  let kernelIndicator : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  let K := cfc kernelIndicator B
  let fill : ℝ → ℝ := fun t => t + kernelIndicator t
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) :=
    B.finite_real_spectrum.continuousOn f
  have hK : K.PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    refine cfc_nonneg (f := kernelIndicator) (a := B) ?_
    intro t _
    by_cases ht : t = 0 <;> simp [kernelIndicator, ht]
  have hBK : B * K = 0 := by
    have hmul := cfc_mul (fun t : ℝ => t) kernelIndicator B (hcont _) (hcont _)
    rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint] at hmul
    have hzero : (fun t => t * kernelIndicator t) = (fun _ : ℝ => 0) := by
      funext t
      by_cases ht : t = 0 <;> simp [kernelIndicator, ht]
    change B * cfc kernelIndicator B = 0
    rw [← hmul, hzero, cfc_const_zero]
  have hAK : A * K = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    exact hAB (K *ᵥ v) (by rw [Matrix.mulVec_mulVec, hBK, Matrix.zero_mulVec])
  have hfill : cfc fill B = B + K := by
    change cfc (fun t => (fun x : ℝ => x) t + kernelIndicator t) B =
      B + cfc kernelIndicator B
    rw [cfc_add B _ _ (hcont _) (hcont _), cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]
  have hBfill : (B + K).PosDef := by
    rw [← hfill]
    apply IsStrictlyPositive.posDef
    refine (cfc_isStrictlyPositive_iff fill B (hcont _) hB.isHermitian.isSelfAdjoint).2 ?_
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hB.eigenvalues_nonneg i
    by_cases hz : t = 0
    · simp [fill, kernelIndicator, hz]
    · simpa [fill, kernelIndicator, hz] using lt_of_le_of_ne ht0 (Ne.symm hz)
  have hlog : cfc Real.log (B + K) = cfc Real.log B := by
    rw [← hfill, ← cfc_comp Real.log fill B hB.isHermitian.isSelfAdjoint
      ((B.finite_real_spectrum.image fill).continuousOn _) (hcont _)]
    apply cfc_congr
    intro t _
    by_cases ht : t = 0 <;> simp [fill, kernelIndicator, ht]

  let E := forwardProfile hA.isHermitian hB.isHermitian
  let F := forwardProfile hA.isHermitian hBfill.isHermitian
  have hpencil (s : ℝ) : A - s • (B + K) = (A - s • B) - s • K := by
    rw [smul_add, sub_sub]
  have hprofile (s : ℝ) (hs : 0 ≤ s) : F s = E s := by
    have hX := hA.isHermitian.sub (hB.isHermitian.smul (IsSelfAdjoint.all s))
    have hzero : (A - s • B) * (s • K) = 0 := by
      simp only [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, hAK, hBK,
        smul_zero, sub_zero]
    unfold F E forwardProfile
    have sameTrace (Z : Matrix n n ℂ) (hZ : Z.IsHermitian)
        (heq : Z = (A - s • B) - s • K) :
        rtrace (hermPosPart hZ) = rtrace (hermPosPart hX) := by
      subst Z
      exact rtrace_hermPosPart_sub_psd_of_mul_eq_zero hX (hK.smul hs) hzero
    exact sameTrace _ _ (hpencil s)

  let L (s : ℝ) := (E s - rtrace (A - s • B)) / s
  let R (s : ℝ) := E s / s
  let Lfill (s : ℝ) := (F s - rtrace (A - s • (B + K))) / s
  let Rfill (s : ℝ) := F s / s
  obtain ⟨hLfill, hRfill, heq⟩ := integral_forwardProfile_eq_umegaki hA hBfill
  change IntegrableOn Lfill (Ioo 0 1) at hLfill
  change IntegrableOn Rfill (Ioi 1) at hRfill
  have hleft : EqOn Lfill (fun s => L s + rtrace K) (Ioo 0 1) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    dsimp only [Lfill, L]
    rw [hprofile s hs0.le, hpencil, rtrace_sub]
    have htrace : rtrace (s • K) = s * rtrace K := by
      simp [rtrace, Matrix.trace_smul, Complex.real_smul]
    rw [htrace]
    field_simp [hs0.ne']
    ring
  have hright : EqOn Rfill R (Ioi 1) := by
    intro s hs
    have hs1 : 1 < s := hs
    change F s / s = E s / s
    rw [hprofile s (zero_lt_one.trans hs1).le]
  have hconst : IntegrableOn (fun _ : ℝ => rtrace K) (Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hL : IntegrableOn L (Ioo 0 1) := by
    refine (hLfill.sub hconst).congr_fun (fun s hs => ?_) measurableSet_Ioo
    change Lfill s - rtrace K = L s
    rw [hleft hs, add_sub_cancel_right]
  have hLI : (∫ s in Ioo (0 : ℝ) 1, Lfill s) =
      (∫ s in Ioo (0 : ℝ) 1, L s) + rtrace K := by
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, (L s + rtrace K) :=
        setIntegral_congr_fun measurableSet_Ioo hleft
      _ = _ := by
        rw [integral_add hL hconst, integral_const, measureReal_restrict_apply_univ,
          Real.volume_real_Ioo]
        norm_num
  have hRI : (∫ s in Ioi (1 : ℝ), Rfill s) = ∫ s in Ioi (1 : ℝ), R s :=
    setIntegral_congr_fun measurableSet_Ioi hright
  change (A * (CFC.log A - cfc Real.log (B + K))).trace.re =
    (∫ s in Ioo (0 : ℝ) 1, Lfill s) + (∫ s in Ioi (1 : ℝ), Rfill s) +
      rtrace (A - (B + K)) at heq
  rw [hlog, hLI, hRI, ← sub_sub A B K, rtrace_sub (A - B) K] at heq
  refine ⟨hL, hRfill.congr_fun hright measurableSet_Ioi, ?_⟩
  change (A * (CFC.log A - cfc Real.log B)).trace.re =
    (∫ s in Ioo (0 : ℝ) 1, L s) + (∫ s in Ioi (1 : ℝ), R s) + rtrace (A - B)
  linarith only [heq]

/-- A positive trace-preserving map has entropy loss equal to the integral of
the forward-profile difference divided by the parameter. Each reference kernel
must lie in the kernel of its numerator. -/
theorem relativeEntropyLoss_eq_integral_helstromGapDensity_of_support
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (htr : ∀ X, (T X).trace = X.trace) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hin : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0)
    (hout : ∀ v, T B *ᵥ v = 0 → T A *ᵥ v = 0) :
    IntegrableOn (helstromGapDensity T A B) (Ioi 0) ∧
    (A * (CFC.log A - CFC.log B)).trace.re -
      (T A * (CFC.log (T A) - CFC.log (T B))).trace.re =
      ∫ s in Ioi (0 : ℝ), helstromGapDensity T A B s := by
  let E := forwardProfile hA.isHermitian hB.isHermitian
  let F := forwardProfile (hpos A hA).isHermitian (hpos B hB).isHermitian
  let g := helstromGapDensity T A B
  have hdensity (s : ℝ) : g s = (E s - F s) / s := by
    unfold g helstromGapDensity
    rw [← div_div, ← helstromGap,
      helstromGap_eq_forwardProfile_sub T htr hA.isHermitian hB.isHermitian
        (hpos A hA).isHermitian (hpos B hB).isHermitian]
  let li (s : ℝ) := (E s - rtrace (A - s • B)) / s
  let lo (s : ℝ) := (F s - rtrace (T A - s • T B)) / s
  let ri (s : ℝ) := E s / s
  let ro (s : ℝ) := F s / s
  obtain ⟨hLi, hRi, hinput⟩ := integral_forwardProfile_eq_umegaki_of_support hA hB hin
  obtain ⟨hLo, hRo, houtput⟩ :=
    integral_forwardProfile_eq_umegaki_of_support (hpos A hA) (hpos B hB) hout
  have hpencil (s : ℝ) : T A - s • T B = T (A - s • B) := by
    have hs : T (s • B) = s • T B := (T.restrictScalars ℝ).map_smul s B
    rw [map_sub, hs]
  have hleft : (fun s => li s - lo s) = g := by
    funext s
    simp only [li, lo, hdensity, hpencil, rtrace, htr, ← sub_div]
    congr 1
    ring
  have hright : (fun s => ri s - ro s) = g :=
    funext fun s => (sub_div _ _ _).symm.trans (hdensity s).symm
  have hL : IntegrableOn g (Ioo 0 1) := hleft ▸ hLi.sub hLo
  have hR : IntegrableOn g (Ioi 1) := hright ▸ hRi.sub hRo
  have hL' : IntegrableOn g (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hunion := Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨hunion ▸ hL'.union hR, ?_⟩
  change _ = ∫ s in Ioi (0 : ℝ), g s
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hL' hR,
    integral_Ioc_eq_integral_Ioo]
  nth_rw 1 [← hleft]
  rw [integral_sub hLi hLo, ← hright, integral_sub hRi hRo]
  change (A * (CFC.log A - cfc Real.log B)).trace.re -
    (T A * (CFC.log (T A) - cfc Real.log (T B))).trace.re = _
  have htrace : rtrace (T A - T B) = rtrace (A - B) := by
    simp only [← map_sub, rtrace, htr]
  rw [hinput, houtput, htrace]
  ring

private theorem finiteTraceLog_eq_matrix (ρ σ : DensityState n) :
    finiteTraceLogRelativeEntropy ρ σ =
      (CStarMatrix.ofMatrix.symm ρ.1 *
        (CFC.log (CStarMatrix.ofMatrix.symm ρ.1) -
          CFC.log (CStarMatrix.ofMatrix.symm σ.1))).trace.re := by
  have mapLog (τ : DensityState n) :
      CStarMatrix.ofMatrix (CFC.log (CStarMatrix.ofMatrix.symm τ.1)) = CFC.log τ.1 := by
    have h := (density_posSemidef τ).isHermitian.isSelfAdjoint
    exact StarAlgHomClass.map_cfc CStarMatrix.ofMatrixStarAlgEquiv Real.log _
      ((CStarMatrix.ofMatrix.symm τ.1).finite_real_spectrum.continuousOn _)
      CStarMatrix.ofMatrixL.continuous h h
  unfold finiteTraceLogRelativeEntropy
  rw [← mapLog ρ, ← mapLog σ]
  rfl

/-- For a quantum channel, input support inclusion suffices for the integral
of the entropy loss on the finite branches of support-aware relative entropy. -/
theorem integral_forwardProfile_loss_channel (Φ : QuantumChannel n k) (ρ σ : DensityState n)
    (hs : SupportContained ρ σ) :
    let E := forwardProfile (density_posSemidef ρ).isHermitian (density_posSemidef σ).isHermitian
    let F := forwardProfile (density_posSemidef (Φ.mapState ρ)).isHermitian
      (density_posSemidef (Φ.mapState σ)).isHermitian
    IntegrableOn (fun s => (E s - F s) / s) (Ioi 0) ∧
    finiteTraceLogRelativeEntropy ρ σ -
      finiteTraceLogRelativeEntropy (Φ.mapState ρ) (Φ.mapState σ) =
      ∫ s in Ioi (0 : ℝ), (E s - F s) / s := by
  dsimp only
  let : Nonempty n :=
    D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction.state_nonempty
      ⟨density_posSemidef ρ, ρ.trace_eq_one⟩
  let : Nonempty k :=
    D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction.state_nonempty
      ⟨density_posSemidef (Φ.mapState ρ), (Φ.mapState ρ).trace_eq_one⟩
  let model :=
    D5.S3.Quantum.Divergence.CanonicalChannelDPI.supported_relative_modular_model Φ ρ σ hs
  have hout := model.outputSupport
  let T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ := CStarMatrix.ofMatrixₗ.symm.toLinearMap.comp
    (Φ.toCompletelyPositiveMap.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)
  have hpos (X : Matrix n n ℂ) (hX : X.PosSemidef) : (T X).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp
      (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm
        (map_nonneg Φ.toCompletelyPositiveMap
          (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hX.nonneg)))
  have htr (X : Matrix n n ℂ) : (T X).trace = X.trace :=
    Φ.trace_preserving (CStarMatrix.ofMatrix X)
  have hin' : ∀ v, CStarMatrix.ofMatrix.symm σ.1 *ᵥ v = 0 →
      CStarMatrix.ofMatrix.symm ρ.1 *ᵥ v = 0 := fun _ hv => hs hv
  have hout' : ∀ v, T (CStarMatrix.ofMatrix.symm σ.1) *ᵥ v = 0 →
      T (CStarMatrix.ofMatrix.symm ρ.1) *ᵥ v = 0 := fun _ hv => hout hv
  rw [finiteTraceLog_eq_matrix, finiteTraceLog_eq_matrix (Φ.mapState ρ)]
  let E := forwardProfile (density_posSemidef ρ).isHermitian (density_posSemidef σ).isHermitian
  let F := forwardProfile (density_posSemidef (Φ.mapState ρ)).isHermitian
    (density_posSemidef (Φ.mapState σ)).isHermitian
  have hdensity : helstromGapDensity T (CStarMatrix.ofMatrix.symm ρ.1)
      (CStarMatrix.ofMatrix.symm σ.1) = fun s => (E s - F s) / s := by
    funext s
    unfold helstromGapDensity
    rw [← div_div, ← helstromGap,
      helstromGap_eq_forwardProfile_sub T htr (density_posSemidef ρ).isHermitian
        (density_posSemidef σ).isHermitian
        (density_posSemidef (Φ.mapState ρ)).isHermitian
        (density_posSemidef (Φ.mapState σ)).isHermitian]
  have h := relativeEntropyLoss_eq_integral_helstromGapDensity_of_support T hpos htr
    (density_posSemidef ρ) (density_posSemidef σ) hin' hout'
  rwa [hdensity] at h

#print axioms integral_forwardProfile_eq_umegaki_of_support
#print axioms relativeEntropyLoss_eq_integral_helstromGapDensity_of_support
#print axioms integral_forwardProfile_loss_channel

end D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
