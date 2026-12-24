import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the weak-gap depth exponent witness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit AllPathWeakGap

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness

open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P := sInf (centeredProfile A b D 0 '' Ioi 0)
    ∃ z > 0, centeredProfile A b D 0 z = P ∧ ∃ C ≥ 0, ∃ eta > 0,
      ∀ ε ∈ Ioo 0 eta,
      let t := ε^3
      let g := t*z*(1+ε)
      let d := (Real.sqrt 2/2,-(Real.sqrt 2/2))
      let p := ((1-g-g,1),d)
      let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho,t,0,p)
      let Q := sInf (H '' cappedUnitDirections)
      let delta := t+(H p-Q)/(t^2*P)
      let halfGap := (p.1.2-p.1.1)/2
      let meanDepth := (p.1.1+p.1.2)/2
      p ∈ cappedUnitDirections ∧ 0 < delta ∧ delta ≤ C*ε^2 ∧
        |halfGap/(t*z)-1| = ε ∧ |meanDepth-(1-t*z)|/(t*z) = ε

private noncomputable def directionalSquare : Realization signature :=
  realize signature (fun _ _ input => input.2.2.2.2.1^2) (fun e => nomatch e)

private theorem directional_square_rejected : ¬ arena.Law directionalSquare := by
  intro law
  obtain ⟨rho,hInterval,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : rho ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨z,hz,hMin,C,hC,eta,hEta,h⟩ := law hRoot
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  let b := leadingGap rho 1
  let P := sInf (centeredProfile A b D 0 '' Ioi 0)
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hRho.2)
  have hD : 0 < D := by
    dsimp [D]
    apply div_pos (mul_pos hRho.1 _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hRho.2) 2))
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hRho.2)
  have hP : 0 < P := by
    have hMin' : centeredProfile A b D 0 z = P := hMin
    rw [← hMin',centeredProfile,sub_zero,max_eq_right hz.le,neg_zero,max_self]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    positivity
  let ε := min (eta/2) (min 1 (min (1/(2*(P+1))) (1/(2*(C+1)))))
  have he : 0 < ε := lt_min (half_pos hEta) (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have heEta : ε < eta := (min_le_left _ _).trans_lt (half_lt_self hEta)
  have heOne : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hCt := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    (show ε ≤ 1/(2*(C+1)) from
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hPt := (le_div_iff₀ (show 0 < 2*(P+1) by positivity)).mp
    (show ε ≤ 1/(2*(P+1)) from
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he2 : ε^2 ≤ ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr heOne)]
  have he6 : ε^6 ≤ ε := by
    have hPower : ε^5 ≤ 1 := by simpa using pow_le_pow_left₀ he.le heOne 5
    nlinarith only [mul_le_mul_of_nonneg_left hPower he.le]
  have hUpper : C*ε^2 ≤ 1/2 := by
    nlinarith only [hCt,he,mul_le_mul_of_nonneg_left he2 hC]
  have hSmall : (ε^3)^2*P < 1/2 := by
    nlinarith only [hPt,he,mul_le_mul_of_nonneg_right he6 hP.le]
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => p.2.1^2
  have hBound : BddBelow (f '' cappedUnitDirections) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact sq_nonneg _
  let p0 : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(0,1))
  have hp0 : p0 ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [p0],by norm_num [p0],le_rfl⟩,by norm_num [p0,euclideanSquare]⟩
  have hQ : sInf (f '' cappedUnitDirections) ≤ 0 := by
    simpa [f,p0] using (csInf_le hBound ⟨p0,hp0,rfl⟩)
  have hSample := (h ε ⟨he,heEta⟩).2.2.1
  change ε^3+((Real.sqrt 2/2)^2-sInf (f '' cappedUnitDirections))/((ε^3)^2*P) ≤ C*ε^2 at hSample
  have hDirection : (Real.sqrt 2/2)^2 = 1/2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hDirection] at hSample
  have hDen : 0 < (ε^3)^2*P := by positivity
  have hRatio : 1 ≤ (1/2-sInf (f '' cappedUnitDirections))/((ε^3)^2*P) := by
    apply (le_div_iff₀ hDen).2
    linarith only [hSmall,hQ]
  linarith only [hRatio,hUpper,hSample,pow_pos he 3]

noncomputable def depthExponentFamily :
    Registration arena (type_of% @finite_scale_depth_exponent_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_depth_exponent_witness, directionalSquare, directional_square_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual directionalSquare directional_square_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def depthExponentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_depth_exponent_witness) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness.finite_scale_depth_exponent_witness.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness.depthExponentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨depthExponentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness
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


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDepthSharpness
