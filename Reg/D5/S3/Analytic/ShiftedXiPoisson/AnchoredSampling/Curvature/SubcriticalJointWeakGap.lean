import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

/-! The normalized optimal curvature as a readout of the cap and gap weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap SubcriticalJointWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
      (∀ᶠ e in 𝓝[>] 0, cap e < rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
    let delta (e : ℝ) := rho/cap e-1
    Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) →
    let A := rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2)
    let k := (3*leadingGap rho 1/A) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun e => (readModulus (e*share e,e*(1-share e),cap e) -
      diagonalCurvature (cap e) 1)/((delta e)^(3/4 : ℝ)*e^(1/4 : ℝ)))
      (𝓝[>] 0) (𝓝 ((4/3)*A*k))

private noncomputable def witnessOffset (e : ℝ) := e ^ (1/6 : ℝ)
private noncomputable def witnessCap (rho e : ℝ) := rho/(1+witnessOffset e)

private theorem witness_cap_conditions {rho : ℝ} (hr : 0 < rho) :
    Tendsto (witnessCap rho) (𝓝[>] 0) (𝓝 rho) ∧
    (∀ᶠ e in 𝓝[>] (0 : ℝ), witnessCap rho e < rho) ∧
    Tendsto (fun e => e/(rho/witnessCap rho e-1)^5) (𝓝[>] 0) (𝓝 0) := by
  have ht : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hOffset : Tendsto witnessOffset (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1/6) (Or.inr (by norm_num))
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.zero_rpow (by norm_num : (1/6 : ℝ) ≠ 0)] at h'
    exact h'
  have hDen : Tendsto (fun e => 1+witnessOffset e) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hOffset
  constructor
  · have h := (tendsto_const_nhds (x := rho)).div hDen one_ne_zero
    rw [div_one] at h
    exact h
  constructor
  · filter_upwards [ht] with e he
    have hp := Real.rpow_pos_of_pos he (1/6)
    exact (div_lt_iff₀ (by unfold witnessOffset; positivity)).2 (by
      unfold witnessOffset
      nlinarith only [mul_pos hr hp])
  · refine hOffset.congr' ?_
    filter_upwards [ht] with e he
    have hp := Real.rpow_pos_of_pos he (1/6)
    have hδ : rho/witnessCap rho e-1 = witnessOffset e := by
      rw [witnessCap,div_div_cancel₀ hr.ne',add_sub_cancel_left]
    rw [hδ,witnessOffset,← Real.rpow_mul_natCast he.le]
    nth_rw 2 [← Real.rpow_one e]
    rw [← Real.rpow_sub he]
    norm_num

private theorem witness_scale_limit {rho : ℝ} (hr : 0 < rho) :
    Tendsto (fun e : ℝ => (rho/witnessCap rho e-1)^(3/4 : ℝ)*e^(1/4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hCap := (witness_cap_conditions hr).1
  have hDelta : Tendsto (fun e => rho/witnessCap rho e-1) (𝓝[>] 0) (𝓝 0) := by
    simpa [hr.ne'] using ((tendsto_const_nhds (x := rho)).div hCap hr.ne').sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hEps : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun x : ℝ => x^(3/4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto
  have hq : Tendsto (fun x : ℝ => x^(1/4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).tendsto
  simpa only [Function.comp_def,mul_zero] using (hp.comp hDelta).mul (hq.comp hEps)


private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  obtain ⟨hCap,hSub,hRatio⟩ := witness_cap_conditions hr.1
  have hShare : ∀ᶠ _e in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  have hT := h (rho := rho) hRoot (cap := witnessCap rho) hCap hSub (share := fun _ => 0)
    hShare hRatio
  have hProd := hT.mul (witness_scale_limit hr.1)
  rw [mul_zero] at hProd
  have hDiff : Tendsto (fun e => -diagonalCurvature (witnessCap rho e) 1) (𝓝[>] 0) (𝓝 0) := by
    refine hProd.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    have he' : 0 < e := he
    have hδ : rho/witnessCap rho e-1 = witnessOffset e := by
      rw [witnessCap,div_div_cancel₀ hr.1.ne',add_sub_cancel_left]
    have hd : 0 < rho/witnessCap rho e-1 := hδ ▸ Real.rpow_pos_of_pos he' (1/6)
    have hDen : (rho/witnessCap rho e-1)^(3/4 : ℝ)*e^(1/4 : ℝ) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos he' _)).ne'
    simpa only [arena, zeroReadout, realize, zero_sub] using
      div_mul_cancel₀ (-diagonalCurvature (witnessCap rho e) 1) hDen
  have hC : ContinuousAt (fun c : ℝ => diagonalCurvature c 1) rho := by
    simp only [diagonalCurvature,mul_one,one_pow]
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hr.2).ne'])
  have hConst := hC.tendsto.comp hCap
  have hEqual := tendsto_nhds_unique hDiff hConst.neg
  have hPos : 0 < diagonalCurvature rho 1 := by
    have hn : 0 < 8-7*rho+6*rho^2 := by nlinarith only [sq_nonneg (rho-7/12)]
    have hd := sub_pos.mpr hr.2
    simp only [diagonalCurvature,mul_one,one_pow]
    positivity
  linarith only [hEqual,hPos]

noncomputable def subcriticalJointWeakGapFamily :
    Registration arena (type_of% @subcritical_joint_weak_gap_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subcritical_joint_weak_gap_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def subcriticalJointWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_joint_weak_gap_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcritical_joint_weak_gap_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcriticalJointWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨subcriticalJointWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
