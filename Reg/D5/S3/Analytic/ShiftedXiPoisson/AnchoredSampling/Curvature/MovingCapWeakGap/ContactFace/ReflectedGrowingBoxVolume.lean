import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

open Set MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume

private abbrev Input := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ (B,A,G,a,k,ell) => modelMass B A G a k ell) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {A G a k ell : ℝ}, 0 < A → 0 < G → 0 < a → 0 < k →
      ∃ B₀ > 0, ∃ C ≥ 0, ∀ B ≥ B₀,
        |read (B,A,G,a,k,ell) - (16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt A))*(Real.sqrt B)^3| ≤
          C*Real.sqrt B

private theorem law_positive_unit {model : Realization signature} (law : arena.Law model) :
    ∃ B : ℝ, 0 < model.readout () () (B,1,1,1/2,1,0) := by
  obtain ⟨B₀,hB₀,C,hC,hLaw⟩ := law (ell := 0) zero_lt_one zero_lt_one
    (show 0 < (1/2:ℝ) by norm_num) zero_lt_one
  let B := max B₀ (C+1)
  have hBpos : 0 < B := hB₀.trans_le (le_max_left ..)
  have hBC : C+1 ≤ B := le_max_right ..
  have h := (abs_le.mp (hLaw B (le_max_left ..))).1
  norm_num at h
  have hGap : 0 < (16/3)*(Real.sqrt B)^3-C*Real.sqrt B := by
    rw [show (Real.sqrt B)^3 = B*Real.sqrt B by
      calc _ = (Real.sqrt B)^2*Real.sqrt B := by ring
           _ = _ := by rw [Real.sq_sqrt hBpos.le]]
    rw [show (16/3)*(B*Real.sqrt B)-C*Real.sqrt B = ((16/3)*B-C)*Real.sqrt B by ring]
    exact mul_pos (by linarith only [hBC,hC]) (Real.sqrt_pos.mpr hBpos)
  refine ⟨B,?_⟩
  linarith only [h,hGap]

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨B,hB⟩ := law_positive_unit law
  exact (lt_irrefl (0:ℝ)) hB

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  have hLaw : arena.Law actual := @growing_model_mass
  obtain ⟨B,hB⟩ := law_positive_unit hLaw
  refine ⟨(),(0,1,1,1/2,1,0),(B,1,1,1/2,1,0),?_⟩
  change modelMass 0 1 1 (1/2) 1 0 ≠ modelMass B 1 1 (1/2) 1 0
  have hZero : modelMass 0 1 1 (1/2) 1 0 = 0 := by
    unfold modelMass
    simp [D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume.clip]
  rw [hZero]
  exact hB.ne

noncomputable def growingVolumeFamily : Registration arena (type_of% @growing_model_mass) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@growing_model_mass,zeroReadout,zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def growingVolumeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@growing_model_mass) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume.growing_model_mass.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume.growingVolumeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨growingVolumeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
