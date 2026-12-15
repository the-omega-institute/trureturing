import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the weighted contact profile as a real-valued readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped Topology
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchUniformProfile ContactProfileEllipseDeficit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactProfileEllipseDeficit

private abbrev Input := ℝ × ℝ × ℝ × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ (H,D,k,G,L) => contactProfileMass H D k G L) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def capArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G L : ℝ}, 0 < H → 0 < D → 0 < G → 1/√H ≤ L → L ≤ √(1/H+1/D) →
      let C := √(1/H+1/D)
      let a := H*D/(H+D)
      read (H,D,k,G,C)-read (H,D,k,G,L) =
        (16*k/(3*G*√(H+D)))*(1-a*L^2)^((3:ℝ)/2)

private noncomputable def limitArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {H D k G : ℝ}, 0 < H → 0 < D → 0 < G →
      let C := √(1/H+1/D)
      Tendsto (fun e : ℝ => (read (H,D,k,G,C)-read (H,D,k,G,C-e))/e^((3:ℝ)/2))
        (𝓝[>] (0:ℝ)) (𝓝 ((16*k/(3*G*√(H+D)))*(2/C)^((3:ℝ)/2)))

private theorem unit_cap_readout_ne {model : Realization signature} (law : capArena.Law model) :
    model.readout () () (1,1,1,1,√(1/1+1/1)) ≠ model.readout () () (1,1,1,1,1) := by
  have hCut : (1:ℝ) ≤ √(1/1+1/1) := by norm_num
  have hLower : (1:ℝ)/√1 ≤ 1 := by norm_num
  have h := law (H := 1) (D := 1) (k := 1) (G := 1) (L := 1)
    zero_lt_one zero_lt_one zero_lt_one hLower hCut
  dsimp only at h
  have hRhs : 0 < (16*(1:ℝ)/(3*1*√(1+1)))*
      (1-(1*1/(1+1))*(1:ℝ)^2)^((3:ℝ)/2) := by
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  exact sub_ne_zero.mp (h.symm ▸ hRhs.ne')

private theorem cap_zero_rejected : ¬ capArena.Law zeroReadout := by
  intro h
  exact unit_cap_readout_ne h rfl

private theorem limit_zero_rejected : ¬ limitArena.Law zeroReadout := by
  intro law
  have h := law (H := 1) (D := 1) (k := 1) (G := 1) zero_lt_one zero_lt_one zero_lt_one
  let c : ℝ := (16*1/(3*1*√(1+1)))*(2/√(1/1+1/1))^((3:ℝ)/2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hz : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 c) := by
    change Tendsto (fun e : ℝ => ((0:ℝ)-0)/e^((3:ℝ)/2)) (𝓝[>] 0) (𝓝 c) at h
    simpa only [sub_self,zero_div] using h
  exact hc.ne' (tendsto_nhds_unique hz tendsto_const_nhds)

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(),(1,1,1,1,√(1/1+1/1)),(1,1,1,1,1),unit_cap_readout_ne (@contact_profile_ellipse_deficit)⟩

noncomputable def capFamily : Registration capArena
    (type_of% @contact_profile_ellipse_deficit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_ellipse_deficit,zeroReadout,cap_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity capArena.Law
    actual zeroReadout cap_zero_rejected
  dependence := dependent

noncomputable def limitFamily : Registration limitArena
    (type_of% @contact_profile_ellipse_deficit_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contact_profile_ellipse_deficit_limit,zeroReadout,limit_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law
    actual zeroReadout limit_zero_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def capAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_ellipse_deficit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit.contact_profile_ellipse_deficit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit.capFamily
  realizationSource := none
  generated := false
  arena := .source ⟨capArena⟩
  objectArena := .source ⟨capArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capArena ⟨capFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit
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

set_option linter.style.longLine false in
noncomputable def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_profile_ellipse_deficit_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit.contact_profile_ellipse_deficit_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit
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

end ContactProfileEllipseDeficit
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
