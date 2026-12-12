import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The normalized optimal curvature as a readout of the cap and gap weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ w =>
    sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 w.1 w.2.1 w.2.2) p.1 p.2) '' cappedUnitDirections))
    (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {c : ℝ}, c ∈ Ioo 0 1 →
    ∀ share : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), share ε ∈ Icc 0 1) →
      ∃ rho ∈ Ioo (82224 / 100000 : ℝ) (82225 / 100000), anchorRadialNumerator rho = 0 ∧
        let m := min 1 (rho / c)
        let n := fixedCapGapOrder c rho
        let a := fixedCapAnchorGain c rho
        let b := leadingGap c m
        let k := (3 * b / ((n : ℝ) * a)) ^ (((n + 3 : ℕ) : ℝ)⁻¹)
        Tendsto (fun ε =>
          (readModulus (ε * share ε, ε * (1 - share ε), c) - diagonalCurvature c m) /
            ε ^ ((n : ℝ) / ((n + 3 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 ((1 + (n : ℝ) / 3) * a * k ^ n))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hShare : ∀ᶠ _ε in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  obtain ⟨rho, hRho, _, hT⟩ :=
    h (c := 1/2) (by norm_num) (fun _ => 0) hShare
  let n := fixedCapGapOrder (1/2) rho
  have hSub : 1/2 < rho := (by norm_num : (1/2 : ℝ) < 82224/100000).trans hRho.1
  have hm : min 1 (rho / (1/2)) = 1 := min_eq_left ((one_le_div (by norm_num)).2 hSub.le)
  let e : ℝ := (n : ℝ) / ((n + 3 : ℕ) : ℝ)
  have he : 0 < e := by norm_num [e, n, fixedCapGapOrder, hSub]
  have hPower : Tendsto (fun ε : ℝ => ε ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 e (Or.inr he.le)
    simpa only [Real.zero_rpow he.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  let a := fixedCapAnchorGain (1/2) rho
  let b := leadingGap (1/2) (min 1 (rho / (1/2)))
  let k := (3 * b / ((n : ℝ) * a)) ^ (((n + 3 : ℕ) : ℝ)⁻¹)
  have hDiff : Tendsto (fun ε : ℝ => -diagonalCurvature (1/2) 1 / ε ^ e)
      (𝓝[>] 0) (𝓝 ((1 + (n : ℝ) / 3) * a * k ^ n)) := by
    simpa only [n, e, a, b, k, hm, zeroReadout, realize, zero_sub] using hT
  have hProduct := hDiff.mul hPower
  rw [mul_zero] at hProduct
  have hConstant : Tendsto (fun _ : ℝ => -diagonalCurvature (1/2) 1) (𝓝[>] 0) (𝓝 0) := by
    refine hProduct.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε _).ne'
  have hEqual := tendsto_nhds_unique hConstant tendsto_const_nhds
  norm_num [diagonalCurvature] at hEqual

open private pure_anchor_glb_image feasible_nonempty from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨rho, hRho, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hSub : 1/2 < rho := (by norm_num : (1/2 : ℝ) < 82224/100000).trans hRho.1
  have hmHalf : min 1 (rho / (1/2)) = 1 := min_eq_left ((one_le_div (by norm_num)).2 hSub.le)
  have hmThird : min 1 (rho / (1/3)) = 1 :=
    min_eq_left ((one_le_div (by norm_num)).2 ((by norm_num : (1/3 : ℝ) ≤ 1/2).trans hSub.le))
  have hHalf := (pure_anchor_glb_image (c := 1/2) (by norm_num) hRoot).csInf_eq (feasible_nonempty.image _)
  have hThird := (pure_anchor_glb_image (c := 1/3) (by norm_num) hRoot).csInf_eq (feasible_nonempty.image _)
  refine ⟨(), (0, 0, 1/2), (0, 0, 1/3), ?_⟩
  change (sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 0 0 (1/2)) p.1 p.2) '' cappedUnitDirections)) ≠
    sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 0 0 (1/3)) p.1 p.2) '' cappedUnitDirections)
  rw [hHalf, hThird, hmHalf, hmThird]
  norm_num [diagonalCurvature]

noncomputable def fixedCapWeakGapFamily :
    Registration arena (type_of% @fixed_cap_weak_gap_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_cap_weak_gap_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def fixedCapWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_cap_weak_gap_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.fixed_cap_weak_gap_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.fixedCapWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨fixedCapWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
