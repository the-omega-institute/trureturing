import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

/-! The normalized optimal curvature as a readout of the cap and gap weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open private centeredMinimum centered_minimum_lower from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
open private anchorScaleCoefficient anchorScaleCoefficient_pos leadingGap_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open private fifth_root_balance from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let P (w : ℝ) := sInf ((fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2)) '' Ioi 0)
    let Q (t : ℝ) := readModulus (t^5*share t,t^5*(1-share t),cap t)
    Tendsto (fun t => (Q t-diagonalCurvature (cap t) (min 1 (rho/cap t))) /
      (t^2*P ((1-rho/cap t)/t))) (𝓝[>] 0) (𝓝 1)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let b := leadingGap rho 1
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  let P := centeredMinimum A b D 0
  let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
  have hShare : ∀ᶠ _t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  have hLimit := h (rho := rho) hRoot (cap := fun _ => rho) tendsto_const_nhds
    (share := fun _ => 0) hShare
  simp only [div_self hr.1.ne',sub_self,zero_div,min_self] at hLimit
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using anchorScaleCoefficient_pos (c := rho)
      (m := 1) zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 ≤ D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    exact (div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hr.2) 2))).le
  obtain ⟨hk,hBal⟩ := fifth_root_balance hA hb
  change 0 < k at hk
  change 3*b=2*A*k^5 at hBal
  have hP : 0 < P := (show 0 < (5/3 : ℝ)*A*k^2 by positivity).trans_le
    (centered_minimum_lower hA hD hk hBal)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hScale : Tendsto (fun t : ℝ => t^2*P) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hT.pow 2).mul_const P
  have hProd := hLimit.mul hScale
  rw [mul_zero] at hProd
  have hDiff : Tendsto (fun _t : ℝ => -diagonalCurvature rho 1) (𝓝[>] 0) (𝓝 0) := by
    refine hProd.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    simp only [zeroReadout, realize, zero_sub]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 ht'.ne') hP.ne')
  have hEqual := tendsto_nhds_unique hDiff tendsto_const_nhds
  have hPos : 0 < diagonalCurvature rho 1 := by
    have hn : 0 < 8-7*rho+6*rho^2 := by nlinarith only [sq_nonneg (rho-7/12)]
    have hd := sub_pos.mpr hr.2
    simp only [diagonalCurvature,mul_one,one_pow]
    positivity
  linarith only [hEqual,hPos]

noncomputable def allPathWeakGapFamily :
    Registration arena (type_of% @all_path_weak_gap_relative_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_path_weak_gap_relative_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def allPathWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_path_weak_gap_relative_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap.all_path_weak_gap_relative_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap.allPathWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨allPathWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
