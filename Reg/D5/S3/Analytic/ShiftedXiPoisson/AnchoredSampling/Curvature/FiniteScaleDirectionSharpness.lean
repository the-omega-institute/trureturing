import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the squared direction exponent witness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit AllPathWeakGap

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness

open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P := sInf (centeredProfile A b D 0 '' Ioi 0)
    0 < P ∧ ∃ z > 0, centeredProfile A b D 0 z = P ∧
      ∃ C ≥ 0, ∃ eta > 0, ∀ ε ∈ Ioo 0 eta,
        let t := ε^3
        let x : ℝ × ℝ := (1-2*(t*z),1)
        let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho,t,0,p)
        let Q := sInf (H '' cappedUnitDirections)
        ∃ d : ℝ × ℝ,
          let delta := t+(H (x,d)-Q)/(t^2*P)
          (x,d) ∈ cappedUnitDirections ∧ 0 < delta ∧ delta ≤ C*ε^2 ∧
            (d.1+d.2)^2/(t^2*P) = 2*ε^2/P

private noncomputable def negativeDirectionSquare : Realization signature :=
  realize signature (fun _ _ input =>
    let d := input.2.2.2.2
    Neg.neg ((d.1+d.2)^2)) (fun e => nomatch e)

private theorem negative_direction_square_rejected : ¬ arena.Law negativeDirectionSquare := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨hP,z,hz,hMin,C,hC,eta,hEta,h⟩ := law hRoot
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  let P := sInf (centeredProfile A (leadingGap rho 1) D 0 '' Ioi 0)
  let ε := min (eta/2) (min (1/2) (min (1/(2*(P+1))) (1/(2*(C+1)))))
  have he : 0 < ε := lt_min (half_pos hEta) (lt_min (by norm_num)
    (lt_min (by positivity) (by positivity)))
  have heEta : ε < eta := (min_le_left _ _).trans_lt (half_lt_self hEta)
  have hTail : ε ≤ min (1/2) (min (1/(2*(P+1))) (1/(2*(C+1)))) := min_le_right _ _
  have heHalf : ε ≤ 1/2 := hTail.trans (min_le_left _ _)
  have heOne : ε ≤ 1 := heHalf.trans (by norm_num)
  have hCt := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    ((hTail.trans (min_le_right _ _)).trans (min_le_right (1/(2*(P+1))) (1/(2*(C+1)))))
  have hPt := (le_div_iff₀ (show 0 < 2*(P+1) by positivity)).mp
    ((hTail.trans (min_le_right _ _)).trans (min_le_left (1/(2*(P+1))) (1/(2*(C+1)))))
  have he2 : ε^2 ≤ ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr heOne)]
  have he6 : ε^6 ≤ ε := by
    have hPower : ε^5 ≤ 1 := by simpa using pow_le_pow_left₀ he.le heOne 5
    nlinarith only [mul_le_mul_of_nonneg_left hPower he.le]
  have hUpper : C*ε^2 ≤ 1/2 := by
    nlinarith only [hCt,he,mul_le_mul_of_nonneg_left he2 hC]
  have hSmall : (ε^3)^2*P < 1/2 := by
    nlinarith only [hPt,he,mul_le_mul_of_nonneg_right he6 hP.le]
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => -((p.2.1+p.2.2)^2)
  have hBound : BddBelow (f '' cappedUnitDirections) := by
    refine ⟨-2,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hd := hp.2
    change p.2.1^2+p.2.2^2 = 1 at hd
    change -2 ≤ -((p.2.1+p.2.2)^2)
    nlinarith only [hd,sq_nonneg (p.2.1-p.2.2)]
  let v := Real.sqrt 2/2
  have hv : v^2 = 1/2 := by dsimp [v]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  let p0 : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(v,v))
  have hp0 : p0 ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [p0],by norm_num [p0],le_rfl⟩,by
      change v^2+v^2 = 1
      linarith only [hv]⟩
  have hF0 : f p0 = -2 := by change -((v+v)^2) = -2; nlinarith only [hv]
  have hQ : sInf (f '' cappedUnitDirections) ≤ -2 :=
    (csInf_le hBound ⟨p0,hp0,rfl⟩).trans_eq hF0
  obtain ⟨d,_,_,hSample,hDirection⟩ := h ε ⟨he,heEta⟩
  let t := ε^3
  change t+(-((d.1+d.2)^2)-sInf (f '' cappedUnitDirections))/(t^2*P) ≤ C*ε^2 at hSample
  change (d.1+d.2)^2/(t^2*P) = 2*ε^2/P at hDirection
  have hDen : 0 < t^2*P := by dsimp [t]; positivity
  have hSquare : (d.1+d.2)^2 = 2*ε^2*t^2 := by
    have hEq := (div_eq_iff hDen.ne').mp hDirection
    rw [hEq]
    field_simp [show P ≠ 0 from hP.ne']
    <;> ring
  have hScale : t^2 ≤ 1 := by
    have ht : 0 ≤ t := pow_nonneg he.le 3
    have htOne : t ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ he.le heOne 3
    simpa only [one_pow] using pow_le_pow_left₀ ht htOne 2
  have heSq : ε^2 ≤ 1/4 := (pow_le_pow_left₀ he.le heHalf 2).trans_eq (by norm_num)
  have hdSmall : (d.1+d.2)^2 ≤ 1/2 := by
    rw [hSquare]
    nlinarith only [heSq,mul_le_of_le_one_right (show 0 ≤ 2*ε^2 by positivity) hScale]
  have hRatio : 1 ≤ (-((d.1+d.2)^2)-sInf (f '' cappedUnitDirections))/(t^2*P) := by
    apply (le_div_iff₀ hDen).2
    linarith only [hQ,hdSmall,hSmall]
  linarith only [hRatio,hUpper,hSample,pow_pos he 3]

noncomputable def directionExponentFamily :
    Registration arena (type_of% @finite_scale_direction_exponent_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_direction_exponent_witness, negativeDirectionSquare, negative_direction_square_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual negativeDirectionSquare negative_direction_square_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def directionExponentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_direction_exponent_witness) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness.finite_scale_direction_exponent_witness.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness.directionExponentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨directionExponentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness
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


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness
