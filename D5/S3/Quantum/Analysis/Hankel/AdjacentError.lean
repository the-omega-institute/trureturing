/- GID: D5/S3/Quantum/Analysis/Hankel/AdjacentError
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform approximation of the adjacent-cell contribution by a Hankel dilation. -/

import D5.S3.Quantum.Analysis.Hankel.CellSymbol
import D5.S3.Quantum.Analysis.Hankel.HalfCells

/-! Uniform approximation of the adjacent-cell contribution by a Hankel dilation. -/

open D5.S3.Quantum.Analysis.TraceClass

section

open ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem initialEmbeddingAdjoint (r ell : ℝ) (hre : r ≤ ell) :
    (initialCellEmbed r ell hre).toContinuousLinearMap.adjoint =
      (cellRestrict r).comp (cellExtend ell).toContinuousLinearMap := by
  change (initialCellEmbedCLM r ell).adjoint = _
  unfold initialCellEmbedCLM
  rw [adjoint_comp]
  change _ ∘L ((cellExtend ell).toContinuousLinearMap.adjoint).adjoint = _
  rw [adjoint_adjoint]
  rfl

theorem crossingOfWholeCompression (r : ℝ) (hr : 0 ≤ r) (A : TraceClass H) :
    crossSandwich (2*r) (TraceClassCompression.compress (frontProjection r hr) A).val =
      adjacentCrossingBlock r hr
        (((cellRestrict r).comp A.val).comp (cellExtend r).toContinuousLinearMap) := by
  ext1 u
  rw [crossSandwich_apply]
  unfold adjacentCrossingBlock
  rw [comp_apply, comp_apply, initialEmbeddingAdjoint, comp_apply]
  change cellReflectionLinear (2*r)
      (cellRestrict (2*r) (frontProjection r hr (A.val (frontProjection r hr (cellExtend (2*r) u))))) =
    cellReflectionLinear (2*r)
      (cellRestrict (2*r) (cellExtend r
        (cellRestrict r (A.val (cellExtend r (cellRestrict r (cellExtend (2*r) u)))))))
  rw [cellExtend_restrict r hr, cellExtend_restrict r hr]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private def extendCellProjection (ell : ℝ) : H →L[ℂ] H :=
  (cellExtend ell).toContinuousLinearMap.comp (cellRestrict ell)

private def extendCellReflection (ell : ℝ) : H →L[ℂ] H :=
  (cellExtend ell).toContinuousLinearMap.comp
    ((cellReflectionLinear ell).toContinuousLinearMap.comp (cellRestrict ell))

private theorem extendCellTrace_identity (ell : ℝ) (T : H →L[ℂ] H) :
    extendCellReflection ell * T * extendCellProjection ell =
      isometricSandwich (cellExtend ell) (crossSandwich ell T) := by
  ext1 u
  change cellExtend ell (cellReflectionLinear ell (cellRestrict ell
      (T (cellExtend ell (cellRestrict ell u))))) =
    cellExtend ell (crossSandwich ell T (cellRestrict ell u))
  rw [crossSandwich_apply]

private theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hy0 : 0 ≤ y) : x*y ≤ 1 := by
  have h := mul_le_mul hx hy hy0 zero_le_one
  simpa only [one_mul] using h

private theorem cellMaps_norm (ell : ℝ) :
    ‖extendCellProjection ell‖ ≤ 1 ∧ ‖extendCellReflection ell‖ ≤ 1 := by
  let E := (cellExtend ell).toContinuousLinearMap
  let R := cellRestrict ell
  let J := (cellReflectionLinear ell).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun u => by
    change ‖cellExtend ell u‖ ≤ 1 * ‖u‖
    rw [(cellExtend ell).norm_map, one_mul])
  have hR : ‖R‖ ≤ 1 := by
    change ‖E.adjoint‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hE
  have hJ : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun u => by
    change ‖cellReflectionLinear ell u‖ ≤ 1 * ‖u‖
    rw [(cellReflectionLinear ell).norm_map, one_mul])
  have hJR : ‖J.comp R‖ ≤ 1 :=
    (opNorm_comp_le J R).trans (product_le_one hJ hR (norm_nonneg R))
  exact ⟨(opNorm_comp_le E R).trans (product_le_one hE hR (norm_nonneg R)),
    (opNorm_comp_le E (J.comp R)).trans (product_le_one hE hJR (norm_nonneg _))⟩

private theorem contractive_trace_sandwich
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {T L R : X →L[ℂ] X} (hT : IsTraceClass T) (h : IsTraceClass (L*T*R))
    (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1) : traceNorm (L*T*R) h ≤ traceNorm T hT := by
  have hn := traceNorm_nonneg T hT
  calc
    _ ≤ ‖L‖ * traceNorm T hT * ‖R‖ := traceNorm_mul_mul_le hT h
    _ ≤ 1 * traceNorm T hT * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hl hn) hr (norm_nonneg _)
        (by simpa only [one_mul] using hn)
    _ = _ := by rw [one_mul, mul_one]

private theorem traceNorm_of_extending_cell
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℂ] F) {B : E →L[ℂ] E} {T L R : F →L[ℂ] F}
    (hB : IsTraceClass B) (hT : IsTraceClass T)
    (heq : L * T * R = isometricSandwich J B) (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    traceNorm B hB ≤ traceNorm T hT := by
  obtain ⟨hEx, hnorm⟩ := isometricSandwich_traceNorm J B hB
  let hM : IsTraceClass (L * T * R) := heq.symm ▸ hEx
  calc
    _ = traceNorm (isometricSandwich J B) hEx := hnorm.symm
    _ = traceNorm (L * T * R) hM := (traceNorm_transport heq hM).symm
    _ ≤ _ := contractive_trace_sandwich hT hM hL hR

theorem crossSandwich_traceNorm_le (ell : ℝ) {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (hC : IsTraceClass (crossSandwich ell T)) :
    traceNorm (crossSandwich ell T) hC ≤ traceNorm T hT := by
  obtain ⟨hP,hF⟩ := cellMaps_norm ell
  exact traceNorm_of_extending_cell (cellExtend ell) hC hT (extendCellTrace_identity ell T) hF hP

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def zeroShiftTrace : TraceClass H :=
  TraceClass.ofOperator (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl)

private theorem reflectedCellSquared (ell : ℝ) (u : Cell ell) :
    cellReflectionLinear ell (cellReflectionLinear ell u) = u :=
  (cellReflection ell).symm_apply_apply u

theorem shiftedCellCompression_zero_traceClass (r : ℝ) (hr : 0 ≤ r) :
    IsTraceClass (shiftedCellCompression r 0) := by
  let J := (cellReflectionLinear r).toContinuousLinearMap
  obtain ⟨ht,_⟩ := forwardCellCrossing_traceClass r hr 0
  have heq : J * forwardCellCrossing r 0 * (1 : Cell r →L[ℂ] Cell r) =
      shiftedCellCompression r 0 := by
    rw [mul_one]
    ext1 u
    change J (forwardCellCrossing r 0 u) = _
    rw [forwardCellCrossing, crossSandwich_apply]
    have h0 : (0 : ℝ) * r / 2 = 0 := by simp
    rw [Nat.cast_zero, h0]
    exact reflectedCellSquared r (shiftedCellCompression r 0 u)
  exact heq ▸ isTraceClass_mul_mul ht

def initialHankelTrace (r : ℝ) (hr : 0 ≤ r) : TraceClass (Cell r) :=
  TraceClass.ofOperator (shiftedCellCompression r 0) (shiftedCellCompression_zero_traceClass r hr)

theorem extend_initialHankel (r : ℝ) (hr : 0 ≤ r) :
    isometricSandwich (cellExtend r) (shiftedCellCompression r 0) =
      (TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace).val := by
  ext1 u
  change cellExtend r
    (cellRestrict r (shiftedOperator 0 (cellExtend r (cellRestrict r u)))) =
      frontProjection r hr (shiftedOperator 0 (frontProjection r hr u))
  rw [cellExtend_restrict r hr, cellExtend_restrict r hr]

private theorem traceNorm_eq_extension
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (E : X →ₗᵢ[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hT : IsTraceClass T)
    (hS : IsTraceClass S) (hEq : isometricSandwich E T = S) :
    traceNorm T hT = traceNorm S hS := by
  obtain ⟨hE, hn⟩ := isometricSandwich_traceNorm E T hT
  exact hn.symm.trans (traceNorm_transport hEq hE)

theorem initialHankelTrace_norm (r : ℝ) (hr : 0 ≤ r) :
    ‖initialHankelTrace r hr‖ =
      ‖TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace‖ := by
  let A := TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace
  change traceNorm (shiftedCellCompression r 0) (shiftedCellCompression_zero_traceClass r hr) =
    traceNorm A.val (TraceClass.isTraceClass_coe A)
  exact traceNorm_eq_extension (cellExtend r) (shiftedCellCompression_zero_traceClass r hr)
    (TraceClass.isTraceClass_coe A) (extend_initialHankel r hr)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem adjacentCrossing_traceClass (r : ℝ) (hr : 0 ≤ r) {T : Cell r →L[ℂ] Cell r}
    (hT : IsTraceClass T) : IsTraceClass (adjacentCrossingBlock r hr T) := by
  let E := initialCellEmbed r (2*r) (by linarith)
  let J := (cellReflectionLinear (2*r)).toContinuousLinearMap
  obtain ⟨hE,_⟩ := isometricSandwich_traceNorm E T hT
  have heq : J * isometricSandwich E T * 1 = adjacentCrossingBlock r hr T := by
    rw [mul_one]
    ext1 x
    rfl
  exact heq ▸ isTraceClass_mul_mul hE

def projectedCrossingTrace (r : ℝ) (hr : 0 ≤ r) : TraceClass (Cell (2*r)) :=
  TraceClass.ofOperator (adjacentCrossingBlock r hr (shiftedCellCompression r 0))
    (adjacentCrossing_traceClass r hr (shiftedCellCompression_zero_traceClass r hr))

private theorem forwardZero_coe (ell : ℝ) (he : 0 ≤ ell) :
    (forwardCellTrace ell he 0).val = crossSandwich ell zeroShiftTrace.val := by
  change crossSandwich ell (shiftedOperator ((0 : ℕ) * ell / 2)) = _
  rw [Nat.cast_zero, zero_mul, zero_div]
  rfl

private theorem projectedCrossing_coe (r : ℝ) (hr : 0 ≤ r) :
    (projectedCrossingTrace r hr).val =
      crossSandwich (2*r) (TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace).val :=
  (crossingOfWholeCompression r hr zeroShiftTrace).symm

private theorem crossing_difference_coe (r : ℝ) (hr : 0 ≤ r) :
    ((forwardCellTrace (2*r) (by positivity) 0) - projectedCrossingTrace r hr).val =
      crossSandwich (2*r)
        (zeroShiftTrace - TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace).val := by
  change (forwardCellTrace (2*r) (by positivity) 0).val -
    (projectedCrossingTrace r hr).val = _
  rw [forwardZero_coe, projectedCrossing_coe]
  exact (map_sub _ _ _).symm

private theorem traceClass_norm_eq
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (S : TraceClass X) {T : X →L[ℂ] X} (heq : S.val = T) (hT : IsTraceClass T) :
    ‖S‖ = traceNorm T hT :=
  traceNorm_transport heq (TraceClass.isTraceClass_coe S)

private theorem crossing_norm_of_halfline (ell : ℝ) (Y : TraceClass (Cell ell))
    (X : TraceClass H) (hEq : Y.val = crossSandwich ell X.val) : ‖Y‖ ≤ ‖X‖ := by
  let hY : IsTraceClass (crossSandwich ell X.val) := hEq ▸ TraceClass.isTraceClass_coe Y
  calc
    _ = traceNorm (crossSandwich ell X.val) hY := traceClass_norm_eq Y hEq hY
    _ ≤ _ := crossSandwich_traceNorm_le ell (TraceClass.isTraceClass_coe X) hY

theorem crossing_difference_norm_le (r : ℝ) (hr : 0 ≤ r) :
    ‖forwardCellTrace (2*r) (by positivity) 0 - projectedCrossingTrace r hr‖ ≤
      ‖zeroShiftTrace - TraceClassCompression.compress (frontProjection r hr) zeroShiftTrace‖ := by
  exact crossing_norm_of_halfline (2*r) _ _ (crossing_difference_coe r hr)

theorem phasedAdjacent_compression_error (r : ℝ) (hr : 1/2 ≤ r) (θ : ℝ) :
    let h := show 0 ≤ r from by linarith
    ‖phasedCrossingPair (2*r) (by positivity) θ 0 -
        phasePair (Complex.exp ((θ : ℂ) * Complex.I)) (projectedCrossingTrace r h)‖ ≤
      2 * (cellDecayConstant * (1 + r) * exp (-r / 2)) := by
  let h : 0 ≤ r := by linarith
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : 0 ≤ 2*r := by positivity
  have hphase : phasedCrossingPair (2*r) he θ 0 =
      phasePair z (forwardCellTrace (2*r) he 0) := by
    unfold phasedCrossingPair z
    simp
  change ‖phasedCrossingPair (2*r) he θ 0 - phasePair z (projectedCrossingTrace r h)‖ ≤ _
  rw [hphase]
  calc
    _ ≤ 2 * ‖forwardCellTrace (2*r) he 0 - projectedCrossingTrace r h‖ :=
      phasePair_difference_norm_le z hz _ _
    _ ≤ 2 * ‖zeroShiftTrace - TraceClassCompression.compress (frontProjection r h) zeroShiftTrace‖ :=
      mul_le_mul_of_nonneg_left (crossing_difference_norm_le r h) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (originalOperator_frontCompression_error r hr) (by norm_num)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem adjacentBlock_smul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (T : Cell r →L[ℂ] Cell r) :
    adjacentCrossingBlock r hr (z • T) = z • adjacentCrossingBlock r hr T := by
  ext1 x
  unfold adjacentCrossingBlock
  simp only [comp_apply, smul_apply, map_smul]

private theorem phasePair_projected_coe (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    (phasePair z (projectedCrossingTrace r hr)).val =
      (adjacentCrossingBlock r hr (z • (initialHankelTrace r hr).val)).adjoint +
        adjacentCrossingBlock r hr (z • (initialHankelTrace r hr).val) := by
  let T := adjacentCrossingBlock r hr (initialHankelTrace r hr).val
  change z • T + star z • star T = _
  rw [adjacentBlock_smul, ← star_eq_adjoint, star_smul]
  exact add_comm _ _

private theorem traceClass_norm_of_transport
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (S : TraceClass X) {T : X →L[ℂ] X} (hT : IsTraceClass T) (heq : S.val = T) :
    ‖S‖ = traceNorm T hT :=
  traceNorm_transport heq (TraceClass.isTraceClass_coe S)

theorem norm_projectedPhasePair (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖phasePair z (projectedCrossingTrace r hr)‖ = 2 * ‖initialHankelTrace r hr‖ := by
  let T := z • initialHankelTrace r hr
  obtain ⟨h, hh⟩ := adjacentCrossingBlock_traceNorm r hr T.val (TraceClass.isTraceClass_coe T)
  calc
    _ = traceNorm _ h :=
      traceClass_norm_of_transport _ h (phasePair_projected_coe r hr z)
    _ = 2 * ‖T‖ := hh
    _ = _ := by unfold T; rw [norm_smul, hz, one_mul]

theorem phaseSymbol_uniform_Hankel_error (r : ℝ) (hr : 1/2 ≤ r) (θ : ℝ) :
    |‖finiteCellSymbol (2*r) (by linarith) θ‖ - 2 * ‖zeroShiftTrace‖| ≤
      (4 * (distantCellDecayConstant + cellDecayConstant)) * (1 + r) * exp (-r / 2) := by
  let h₀ : 0 ≤ r := by linarith
  let he : 1 ≤ 2*r := by linarith
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let X := finiteCellSymbol (2*r) he θ
  let Y := phasedCrossingPair (2*r) (by positivity) θ 0
  let Z := phasePair z (projectedCrossingTrace r h₀)
  let R := TraceClassCompression.compress (frontProjection r h₀) zeroShiftTrace
  have hD : ‖X - Y‖ ≤ (2 * distantCellDecayConstant) * (1 + 2*r) * exp (-(2*r) / 2) :=
    (finiteCellSymbol_distant_error (2*r) he θ).2
  have hA : ‖Y - Z‖ ≤ 2 * (cellDecayConstant * (1 + r) * exp (-r/2)) :=
    phasedAdjacent_compression_error r hr θ
  have hZ : ‖Z‖ = 2 * ‖R‖ :=
    (norm_projectedPhasePair r h₀ z hz).trans (congrArg (2 * ·) (initialHankelTrace_norm r h₀))
  have hB : ‖zeroShiftTrace - R‖ ≤ cellDecayConstant * (1+r) * exp (-r/2) :=
    originalOperator_frontCompression_error r hr
  have hnum : 0 ≤ distantCellDecayConstant := by
    unfold distantCellDecayConstant
    have h : 0 < 1 - exp (-(1 / 2 : ℝ)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
    positivity [cellDecayConstant_nonneg]
  have hD' : ‖X - Y‖ ≤ 4 * distantCellDecayConstant * (1+r) * exp (-r/2) := by
    have h1 : 1 + 2*r ≤ 2 * (1+r) := by linarith
    have h2 : exp (-(2*r) / 2) ≤ exp (-r/2) := exp_le_exp.mpr (by linarith)
    exact hD.trans (le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
      h2 (exp_pos _).le (by positivity)) (by ring_nf; rfl))
  have hlast : |‖Z‖ - 2 * ‖zeroShiftTrace‖| ≤ 2 * ‖zeroShiftTrace - R‖ := by
    rw [hZ, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := abs_norm_sub_norm_le zeroShiftTrace R
    rwa [abs_sub_comm] at h
  calc
    |‖X‖ - 2 * ‖zeroShiftTrace‖| ≤ (|‖X‖-‖Y‖| + |‖Y‖-‖Z‖|) +
        |‖Z‖ - 2 * ‖zeroShiftTrace‖| := by
      rw [show ‖X‖ - 2 * ‖zeroShiftTrace‖ =
        ((‖X‖-‖Y‖) + (‖Y‖-‖Z‖)) + (‖Z‖ - 2 * ‖zeroShiftTrace‖) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (‖X-Y‖ + ‖Y-Z‖) + 2 * ‖zeroShiftTrace-R‖ :=
      add_le_add (add_le_add (abs_norm_sub_norm_le _ _)
        (abs_norm_sub_norm_le _ _)) hlast
    _ ≤ (4 * distantCellDecayConstant * (1+r) * exp (-r/2) +
        2 * (cellDecayConstant * (1+r) * exp (-r/2))) +
        2 * (cellDecayConstant * (1+r) * exp (-r/2)) :=
      add_le_add (add_le_add hD' hA) (mul_le_mul_of_nonneg_left hB (by norm_num))
    _ = _ := by ring

end
end D5.S3.Quantum.Analysis.Hankel

end
