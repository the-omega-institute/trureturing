/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteCellKernel
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-class crossing operators and their shifted Hankel kernels. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteWindow
import D5.S3.Quantum.Analysis.Hankel.IntegralKernel
import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization

/-! Trace-class crossing operators and their shifted Hankel kernels. -/

section

open MeasureTheory Set Real ContinuousLinearMap D5.S3.Quantum.Analysis.TraceClass

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def shiftedCellCompression (ell R : ℝ) : Cell ell →L[ℂ] Cell ell :=
  ((cellRestrict ell).comp (shiftedOperator R)).comp (cellExtend ell).toContinuousLinearMap

theorem shiftedCellCompression_ae (ell R : ℝ) (hR : 0 ≤ R) (u : Cell ell) :
    (shiftedCellCompression ell R u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x =>
      ∫ y, (kernel (2 * R + x + y) : ℂ) * u y ∂cellMeasure ell := by
  have hker : ∀ᵐ x ∂cellMeasure ell, shiftedOperator R (cellExtend ell u) x =
      ∫ y, (kernel (2 * R + x + y) : ℂ) * cellExtend ell u y ∂μ := by
    exact (congrArg (fun ν => ∀ᵐ x ∂ν, shiftedOperator R (cellExtend ell u) x =
      ∫ y, (kernel (2 * R + x + y) : ℂ) * cellExtend ell u y ∂μ) (restricted_cell_eq ell)).mp
        (ae_restrict_of_ae (shiftedOperator_ae_eq_kernel R hR (cellExtend ell u)))
  filter_upwards [cellRestrict_ae ell (shiftedOperator R (cellExtend ell u)), hker] with x hx hk
  change cellRestrict ell (shiftedOperator R (cellExtend ell u)) x = _
  let g (y : ℝ) : ℂ := (kernel (2 * R + x + y) : ℂ) * u y
  rw [hx, hk]
  change _ = ∫ y, g y ∂cellMeasure ell
  rw [← congrArg (fun ν => ∫ y, g y ∂ν) (restricted_cell_eq ell), ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [cellExtend_ae ell u] with y hy
  rw [hy]
  dsimp only [g]
  by_cases hs : y ∈ Ioo 0 ell
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]

def crossSandwich (ell : ℝ) : (H →L[ℂ] H) →L[ℂ] (Cell ell →L[ℂ] Cell ell) :=
  (compL ℂ (Cell ell) H (Cell ell)
    ((cellReflectionLinear ell).toContinuousLinearMap.comp (cellRestrict ell))).comp
    ((compL ℂ (Cell ell) H H).flip (cellExtend ell).toContinuousLinearMap)

theorem crossSandwich_apply (ell : ℝ) (T : H →L[ℂ] H) (u : Cell ell) :
    crossSandwich ell T u = cellReflectionLinear ell (cellRestrict ell (T (cellExtend ell u))) := rfl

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
  have hE : ‖E‖ ≤ 1 := (cellExtend ell).norm_toContinuousLinearMap_le
  have hR : ‖R‖ ≤ 1 := cellRestrict_opNorm_le ell
  have hJ : ‖J‖ ≤ 1 := (cellReflectionLinear ell).norm_toContinuousLinearMap_le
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


theorem crossing_norm_of_halfline (ell : ℝ) (Y : TraceClass (Cell ell))
    (X : TraceClass H) (hEq : Y.val = crossSandwich ell X.val) : ‖Y‖ ≤ ‖X‖ := by
  let hY : IsTraceClass (crossSandwich ell X.val) := hEq ▸ TraceClass.isTraceClass_coe Y
  calc
    _ = traceNorm (crossSandwich ell X.val) hY := traceNorm_transport hEq (TraceClass.isTraceClass_coe Y)
    _ ≤ _ := crossSandwich_traceNorm_le ell (TraceClass.isTraceClass_coe X) hY

def forwardCellCrossing (ell : ℝ) (m : ℕ) : Cell ell →L[ℂ] Cell ell :=
  crossSandwich ell (shiftedOperator (m * ell / 2))

theorem forwardCellCrossing_ae (ell : ℝ) (he : 0 ≤ ell) (m : ℕ) (u : Cell ell) :
    (forwardCellCrossing ell m u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x =>
      ∫ y, (kernel ((m + 1 : ℝ) * ell + y - x) : ℂ) * u y ∂cellMeasure ell := by
  let R : ℝ := m * ell / 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcomp := shiftedCellCompression_ae ell R hR u
  filter_upwards [cellReflectionLinear_ae ell (shiftedCellCompression ell R u),
    (cellReflection_measurePreserving ell).quasiMeasurePreserving.ae hcomp] with x hx hy
  unfold forwardCellCrossing
  rw [crossSandwich_apply]
  change cellReflectionLinear ell (shiftedCellCompression ell R u) x = _
  rw [hx, hy]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [show 2 * R + (ell - x) + y = (m + 1 : ℝ) * ell + y - x by unfold R; ring]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private def reflectedVector (ell : ℝ) (u : H) : Cell ell :=
  cellReflectionLinear ell (cellRestrict ell u)

private def cellSummandTrace (ell R : ℝ) {a : ℝ} (ha : 0 < a) : TraceClass (Cell ell) :=
  (↑(exp (-(2 * R * a))) : ℂ) •
    ((↑(2 * R) : ℂ) • rankOneTrace (reflectedVector ell (expVector ha)) (cellRestrict ell (expVector ha)) +
      rankOneTrace (reflectedVector ell (linearExpVector ha)) (cellRestrict ell (expVector ha)) +
      rankOneTrace (reflectedVector ell (expVector ha)) (cellRestrict ell (linearExpVector ha)))

private theorem crossSandwich_rankOne (ell : ℝ) (u v : H) :
    crossSandwich ell (rankOne ℂ u v) =
      rankOne ℂ (reflectedVector ell u) (cellRestrict ell v) := by
  change
    (((cellReflectionLinear ell).toContinuousLinearMap.comp (cellRestrict ell)).comp
      ((rankOne ℂ u v).comp (cellExtend ell).toContinuousLinearMap)) = _
  rw [rankOne_comp, comp_rankOne]
  rfl

private theorem cellForget_summand (ell R : ℝ) {a : ℝ} (ha : 0 < a) :
    QuantumLogEnergy.operatorCLM (H := Cell ell) (cellSummandTrace ell R ha) = crossSandwich ell (shiftSummand R ha) := by
  unfold cellSummandTrace shiftSummand
  simp only [map_smul, map_add, crossSandwich_rankOne]
  rfl

private theorem cellSummandTrace_norm_le (ell R : ℝ) (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a) :
    ‖cellSummandTrace ell R ha‖ ≤
      exp (-(2 * R * a)) * (R / a + 1 / (sqrt 2 * a ^ 2)) := by
  let X := shiftSummandTrace R ha
  let Y := cellSummandTrace ell R ha
  have hX : X.val = shiftSummand R ha := rfl
  have hY : Y.val = crossSandwich ell X.val := (cellForget_summand ell R ha).trans
    (congrArg (crossSandwich ell) hX.symm)
  exact (crossing_norm_of_halfline ell Y X hY).trans (shiftSummandTrace_norm_le R hR ha)

set_option maxHeartbeats 900000 in
private theorem cellSeries_has_traceNorm_bound (ell R : ℝ) (hR : 0 ≤ R) :
    ∃ h : IsTraceClass (crossSandwich ell (shiftedOperator R)),
      traceNorm (crossSandwich ell (shiftedOperator R)) h ≤ (1 / (4 * π ^ 2)) *
        ∑' q : ℕ, exp (-(2 * R * rate q)) * (R / rate q + 1 / (sqrt 2 * rate q ^ 2)) := by
  let f (q : ℕ) := cellSummandTrace ell R (rate_pos q)
  let c : ℂ := (1 / (4 * π ^ 2) : ℝ)
  let T : TraceClass (Cell ell) := c • ∑' q, f q
  let g (q : ℕ) := exp (-(2 * R * rate q)) * (R / rate q + 1 / (sqrt 2 * rate q ^ 2))
  have hgs : Summable g := summable_hankel_tail_trace_majorant R hR
  have hb (q : ℕ) : ‖f q‖ ≤ g q := cellSummandTrace_norm_le ell R hR (rate_pos q)
  have hs : Summable f := Summable.of_norm_bounded hgs hb
  have hnorm : Summable (fun q => ‖f q‖) := hgs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hmaps : Summable (fun q : ℕ => shiftSummand R (rate_pos q)) :=
    summable_shiftSummand R hR
  have hT : T.1 = crossSandwich ell (shiftedOperator R) := by
    change QuantumLogEnergy.operatorCLM (H := Cell ell) T = _
    rw [show T = c • ∑' q, f q from rfl, map_smul, (QuantumLogEnergy.operatorCLM (H := Cell ell)).map_tsum hs]
    unfold shiftedOperator
    rw [map_smul, (crossSandwich ell).map_tsum hmaps]
    simp only [f, cellForget_summand]
    rfl
  have hC : ‖c‖ = 1 / (4 * π ^ 2) := by
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hB : ‖T‖ ≤ (1 / (4 * π ^ 2)) * ∑' q, g q := by
    rw [show T = c • ∑' q, f q from rfl, norm_smul, hC]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hnorm).trans
      (hnorm.tsum_le_tsum hb hgs)) (by positivity)
  refine ⟨hT ▸ TraceClass.isTraceClass_coe T, ?_⟩
  rw [← (traceNorm_transport hT (TraceClass.isTraceClass_coe T)), ← TraceClass.norm_eq_traceNorm]
  exact hB

theorem forwardCellCrossing_traceClass (ell : ℝ) (he : 0 ≤ ell) (m : ℕ) :
    ∃ h : IsTraceClass (forwardCellCrossing ell m),
      traceNorm (forwardCellCrossing ell m) h ≤ (1 / (4 * π ^ 2)) *
        ∑' q : ℕ, exp (-(2 * (m * ell / 2) * rate q)) *
          ((m * ell / 2) / rate q + 1 / (sqrt 2 * rate q ^ 2)) := by
  have hR : 0 ≤ (m : ℝ) * ell / 2 := by positivity
  exact cellSeries_has_traceNorm_bound ell (m * ell / 2) hR

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def forwardCellTrace (ell : ℝ) (he : 0 ≤ ell) (m : ℕ) : TraceClass (Cell ell) :=
  TraceClass.ofOperator (forwardCellCrossing ell m) (forwardCellCrossing_traceClass ell he m).choose

def cellDecayConstant : ℝ :=
  (4 * sqrt 2 + 2) / (4 * π ^ 2 * (1 - exp (-(1 / 2))))

theorem cellDecayConstant_nonneg : 0 ≤ cellDecayConstant := by
  have h : 0 < 1 - exp (-(1 / 2 : ℝ)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold cellDecayConstant
  positivity

theorem forwardCellTrace_norm_le (ell : ℝ) (he : 0 ≤ ell) (m : ℕ)
    (hm : 1/2 ≤ (m : ℝ) * ell) :
    ‖forwardCellTrace ell he m‖ ≤
      cellDecayConstant * (1 + (m : ℝ) * ell) * exp (-(m : ℝ) * ell / 2) := by
  let R : ℝ := m * ell / 2
  let g (q : ℕ) : ℝ := exp (-(2 * R * rate q)) * (R / rate q + 1 / (sqrt 2 * rate q ^ 2))
  have hR : 0 ≤ R := by unfold R; positivity
  have h2R : 1/2 ≤ 2 * R := by unfold R; linarith
  have hsqrt : 0 < sqrt (2 : ℝ) := sqrt_pos.2 (by norm_num)
  have hg (q : ℕ) : g q ≤ frontCompressionMajorant (2 * R) q := by
    unfold g frontCompressionMajorant
    rw [show -(2 * R * rate q) = -rate q * (2 * R) by ring]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have ha : 0 < rate q := rate_pos q
    have hinv : 1 / sqrt (2 : ℝ) ≤ sqrt 2 := by
      apply (div_le_iff₀ hsqrt).mpr
      rw [← sq, sq_sqrt (by norm_num)]
      norm_num
    have hleft : 1 / (sqrt 2 * rate q ^ 2) ≤ sqrt 2 / rate q ^ 2 := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hinv (sq_nonneg _)
    have hright : R / rate q ≤ (2 * R) / rate q :=
      div_le_div_of_nonneg_right (by linarith) ha.le
    linarith
  have hs : Summable g := summable_hankel_tail_trace_majorant R hR
  obtain ⟨hgeo, hmajor⟩ := frontCompressionMajorant_sum_le (2 * R) h2R
  have hcoeff : 0 ≤ 1 / (4 * π ^ 2) := by positivity
  calc
    _ ≤ (1 / (4 * π ^ 2)) * ∑' q, g q :=
      (forwardCellCrossing_traceClass ell he m).choose_spec
    _ ≤ (1 / (4 * π ^ 2)) * ∑' q, frontCompressionMajorant (2 * R) q :=
      mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hg hgeo) hcoeff
    _ ≤ (1 / (4 * π ^ 2)) *
        (((4 * sqrt 2 + 2) / (1 - exp (-(1 / 2)))) * (1 + 2 * R) * exp (-(2 * R) / 2)) :=
      mul_le_mul_of_nonneg_left hmajor hcoeff
    _ = _ := by
      have heq : 2 * R = (m : ℝ) * ell := by unfold R; ring
      rw [heq]
      have hexp : -(m * ell) / 2 = -(m : ℝ) * ell / 2 := by ring
      rw [hexp]
      have hgap : 0 < 1 - exp (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      unfold cellDecayConstant
      field_simp [Real.pi_ne_zero, hgap.ne']

end
end D5.S3.Quantum.Analysis.Hankel

end
