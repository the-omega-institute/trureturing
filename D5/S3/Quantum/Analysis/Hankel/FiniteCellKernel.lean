/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteCellKernel
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-class crossing operators and their shifted Hankel kernels. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteWindow
import D5.S3.Quantum.Analysis.Hankel.IntegralKernel
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization

/-! Trace-class crossing operators and their shifted Hankel kernels. -/

section

open MeasureTheory Set Real ContinuousLinearMap

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def shiftedCellCompression (ell R : ℝ) : Cell ell →L[ℂ] Cell ell :=
  ((cellRestrict ell).comp (shiftedOperator R)).comp (cellExtend ell).toContinuousLinearMap

theorem shiftedCellCompression_ae (ell R : ℝ) (hR : 0 ≤ R) (u : Cell ell) :
    (shiftedCellCompression ell R u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x =>
      ∫ y, (kernel (2 * R + x + y) : ℂ) * u y ∂cellMeasure ell := by
  have restrict_eq : μ.restrict (Ioo 0 ell) = cellMeasure ell :=
    Measure.restrict_restrict_of_subset (fun _ h => h.1)
  have hker : ∀ᵐ x ∂cellMeasure ell, shiftedOperator R (cellExtend ell u) x =
      ∫ y, (kernel (2 * R + x + y) : ℂ) * cellExtend ell u y ∂μ := by
    exact (congrArg (fun ν => ∀ᵐ x ∂ν, shiftedOperator R (cellExtend ell u) x =
      ∫ y, (kernel (2 * R + x + y) : ℂ) * cellExtend ell u y ∂μ) restrict_eq).mp
        (ae_restrict_of_ae (shiftedOperator_ae_eq_kernel R hR (cellExtend ell u)))
  filter_upwards [cellRestrict_ae ell (shiftedOperator R (cellExtend ell u)), hker] with x hx hk
  change cellRestrict ell (shiftedOperator R (cellExtend ell u)) x = _
  let g (y : ℝ) : ℂ := (kernel (2 * R + x + y) : ℂ) * u y
  rw [hx, hk]
  change _ = ∫ y, g y ∂cellMeasure ell
  rw [← congrArg (fun ν => ∫ y, g y ∂ν) restrict_eq, ← integral_indicator measurableSet_Ioo]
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

private theorem cellRestrict_norm_le (ell : ℝ) (u : H) :
    ‖cellRestrict ell u‖ ≤ ‖u‖ := by
  let E := (cellExtend ell).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound E zero_le_one (fun v => by
    change ‖cellExtend ell v‖ ≤ 1 * ‖v‖
    rw [(cellExtend ell).norm_map, one_mul])
  have hA : ‖E.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hE
  have hbound := mul_le_mul_of_nonneg_right hA (norm_nonneg u)
  rw [one_mul] at hbound
  exact (E.adjoint.le_opNorm u).trans hbound

private def reflectedVector (ell : ℝ) (u : H) : Cell ell :=
  cellReflectionLinear ell (cellRestrict ell u)

private theorem reflectedVector_norm_le (ell : ℝ) (u : H) :
    ‖reflectedVector ell u‖ ≤ ‖u‖ := by
  rw [reflectedVector, (cellReflectionLinear ell).norm_map]
  exact cellRestrict_norm_le ell u

private theorem reflectedCell_rankOne (ell : ℝ) (u v : H) :
    ((cellReflectionLinear ell).toContinuousLinearMap.comp
      ((cellRestrict ell).comp (rankOne ℂ u v))).comp (cellExtend ell).toContinuousLinearMap =
    rankOne ℂ (reflectedVector ell u) (cellRestrict ell v) := by
  ext1 z
  change cellReflectionLinear ell (cellRestrict ell (rankOne ℂ u v (cellExtend ell z))) = _
  rw [rankOne_apply, rankOne_apply, map_smul, map_smul]
  have h : ⟪v, cellExtend ell z⟫_ℂ = ⟪cellRestrict ell v, z⟫_ℂ := by
    exact (adjoint_inner_left (cellExtend ell).toContinuousLinearMap z v).symm
  rw [h]
  rfl

private def cellSummandTrace (ell R : ℝ) {a : ℝ} (ha : 0 < a) : TraceClass (Cell ell) :=
  (↑(exp (-(2 * R * a))) : ℂ) •
    ((↑(2 * R) : ℂ) • rankOneTrace (reflectedVector ell (expVector ha)) (cellRestrict ell (expVector ha)) +
      rankOneTrace (reflectedVector ell (linearExpVector ha)) (cellRestrict ell (expVector ha)) +
      rankOneTrace (reflectedVector ell (expVector ha)) (cellRestrict ell (linearExpVector ha)))

set_option maxHeartbeats 600000 in
private theorem cellSummandTrace_norm_le (ell R : ℝ) (hR : 0 ≤ R) {a : ℝ} (ha : 0 < a) :
    ‖cellSummandTrace ell R ha‖ ≤
      exp (-(2 * R * a)) * (R / a + 1 / (sqrt 2 * a ^ 2)) := by
  let f := expVector ha
  let g := linearExpVector ha
  have hnorm (u v : H) :
      ‖rankOneTrace (reflectedVector ell u) (cellRestrict ell v)‖ ≤ ‖u‖ * ‖v‖ := by
    rw [rankOneTrace_norm]
    exact mul_le_mul (reflectedVector_norm_le ell u) (cellRestrict_norm_le ell v)
      (norm_nonneg _) (norm_nonneg _)
  let A := (↑(2 * R) : ℂ) • rankOneTrace (reflectedVector ell f) (cellRestrict ell f)
  let B := rankOneTrace (reflectedVector ell g) (cellRestrict ell f)
  let C := rankOneTrace (reflectedVector ell f) (cellRestrict ell g)
  change ‖(↑(exp (-(2 * R * a))) : ℂ) • (A + B + C)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hA : ‖A‖ ≤ (2 * R) * (‖f‖ * ‖f‖) := by
    unfold A
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hnorm f f) (by positivity)
  calc
    _ ≤ (‖A‖ + ‖B‖) + ‖C‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le A B) le_rfl)
    _ ≤ (2 * R) * (‖f‖ * ‖f‖) + ‖g‖ * ‖f‖ + ‖f‖ * ‖g‖ :=
      add_le_add (add_le_add hA (hnorm g f)) (hnorm f g)
    _ = R / a + 1 / (sqrt 2 * a ^ 2) := by
      have ht (x y : ℝ) : y * x + x * y = 2 * x * y := by ring
      rw [← pow_two, add_assoc, ht,
        show ‖f‖ ^ 2 = 1 / (2 * a) from expVector_norm_sq ha,
        show 2 * ‖f‖ * ‖g‖ = 1 / (sqrt 2 * a ^ 2) from
          twice_expVector_norm_mul_linearExpVector_norm ha]
      congr 1
      field_simp [ha.ne']

private theorem crossSandwich_rankOne (ell : ℝ) (u v : H) :
    crossSandwich ell (rankOne ℂ u v) =
      rankOne ℂ (reflectedVector ell u) (cellRestrict ell v) := by
  change
    (((cellReflectionLinear ell).toContinuousLinearMap.comp (cellRestrict ell)).comp
      ((rankOne ℂ u v).comp (cellExtend ell).toContinuousLinearMap)) = _
  simp only [← comp_assoc]
  exact reflectedCell_rankOne ell u v

private theorem cellForget_summand (ell R : ℝ) {a : ℝ} (ha : 0 < a) :
    QuantumLogEnergy.operatorCLM (H := Cell ell) (cellSummandTrace ell R ha) = crossSandwich ell (shiftSummand R ha) := by
  unfold cellSummandTrace shiftSummand
  simp only [map_smul, map_add, crossSandwich_rankOne]
  rfl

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
