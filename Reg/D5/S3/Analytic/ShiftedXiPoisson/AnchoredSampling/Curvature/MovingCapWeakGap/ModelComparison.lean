import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registrations for quadratic control and replacement of the model coefficients. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ModelComparison

open Set Filter Topology LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

universe u

private abbrev quadraticSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actualQuadratic : Realization quadraticSignature :=
  realize quadraticSignature (fun _ _ input => input.1 * input.2^2) (fun e => nomatch e)

private noncomputable def zeroQuadratic : Realization quadraticSignature :=
  realize quadraticSignature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def quadraticArena : Arena where
  signature := quadraticSignature
  Law model :=
    let quadratic := model.readout () ()
    ∀ {ι : Type u} {l : Filter ι} {K a : ℝ}, 0 < K →
    ∀ {f e : ι → ℝ}, Tendsto e l (𝓝 0) →
    (∀ᶠ i in l, quadratic (K, f i-a) ≤ e i) → Tendsto f l (𝓝 a)

private theorem zero_quadratic_rejected : ¬ quadraticArena.{u}.Law zeroQuadratic := by
  intro law
  let i : ULift.{u} Unit := ⟨()⟩
  have h := law (l := pure i) (K := 1) (a := 0) (f := fun _ => 1) (e := fun _ => 0)
    zero_lt_one tendsto_const_nhds (.of_forall fun _ => le_rfl)
  have hEq := tendsto_nhds_unique h (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at hEq

private theorem quadratic_dependence :
    ObservationalDependence quadraticSignature actualQuadratic := by
  intro i
  cases i
  refine ⟨(), (1,0), (1,1), ?_⟩
  norm_num [actualQuadratic, realize]

noncomputable def quadraticFamily :
    Registration quadraticArena (type_of% @tendsto_from_quadratic_control) where
  actual := actualQuadratic
  bridge := Iff.rfl
  variation := ⟨@tendsto_from_quadratic_control, zeroQuadratic, zero_quadratic_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quadraticArena.Law
    actualQuadratic zeroQuadratic zero_quadratic_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
noncomputable def quadraticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_from_quadratic_control) (Realization quadraticSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.tendsto_from_quadratic_control.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison.quadraticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticArena⟩
  objectArena := .source ⟨quadraticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticArena ⟨quadraticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature actualQuadratic.readout actualQuadratic.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison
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

private abbrev energySignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ × ℝ × ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actualEnergy : Realization energySignature :=
  realize energySignature (fun _ _ input =>
    input.1*input.2.2.2.1^2+input.2.1/input.2.2.2.1^3+input.2.2.1*input.2.2.2.2^2)
    (fun e => nomatch e)

private noncomputable def shiftedEnergy : Realization energySignature :=
  realize energySignature (fun _ _ input => actualEnergy.readout () () input + 1)
    (fun e => nomatch e)

private noncomputable def energyArena : Arena where
  signature := energySignature
  Law model :=
    let energy := model.readout () ()
    ∀ {ι : Type u} {l : Filter ι} {A b D w V : ℝ}, 0 < A → 0 < b → 0 < D →
    ∀ {y r B R W E : ι → ℝ}, (∀ᶠ i in l, 0 < y i) →
    Tendsto B l (𝓝 b) → Tendsto R l (𝓝 D) → Tendsto W l (𝓝 w) →
    (∀ᶠ i in l, V ≤ energy (A,b,D,y i,r i-w)) → Tendsto E l (𝓝 V) →
    (∀ K < A, ∀ᶠ i in l, K*(y i)^2+B i/(y i)^3+R i*(r i-W i)^2 ≤ E i) →
    Tendsto (fun i => energy (A,b,D,y i,r i-w)) l (𝓝 V)

private theorem shifted_energy_rejected : ¬ energyArena.{u}.Law shiftedEnergy := by
  intro law
  let i : ULift.{u} Unit := ⟨()⟩
  have h := law (l := pure i) (A := 1) (b := 1) (D := 1) (w := 0) (V := 2)
    (y := fun _ => 1) (r := fun _ => 0) (B := fun _ => 1) (R := fun _ => 1)
    (W := fun _ => 0) (E := fun _ => 2) zero_lt_one zero_lt_one zero_lt_one
    (.of_forall fun _ => zero_lt_one) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (.of_forall fun _ => by norm_num [shiftedEnergy, actualEnergy, realize])
    tendsto_const_nhds (fun K hK => .of_forall fun _ => by norm_num <;> linarith only [hK])
  have hEq := tendsto_nhds_unique h
    (tendsto_const_nhds (x := shiftedEnergy.readout () () (1,1,1,1,(0 : ℝ)-0)))
  norm_num [shiftedEnergy, actualEnergy, realize] at hEq

private theorem energy_dependence : ObservationalDependence energySignature actualEnergy := by
  intro i
  cases i
  refine ⟨(), (1,1,1,1,0), (1,1,1,1,1), ?_⟩
  norm_num [actualEnergy, realize]

noncomputable def energyFamily :
    Registration energyArena (type_of% @model_value_from_local_comparison) where
  actual := actualEnergy
  bridge := Iff.rfl
  variation := ⟨@model_value_from_local_comparison, shiftedEnergy, shifted_energy_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity energyArena.Law
    actualEnergy shiftedEnergy shifted_energy_rejected
  dependence := energy_dependence

set_option linter.style.longLine false in
noncomputable def energyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@model_value_from_local_comparison) (Realization energySignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.model_value_from_local_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison.energyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨energyArena⟩
  objectArena := .source ⟨energyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source energyArena ⟨energyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize energySignature actualEnergy.readout actualEnergy.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison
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

end ModelComparison
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
