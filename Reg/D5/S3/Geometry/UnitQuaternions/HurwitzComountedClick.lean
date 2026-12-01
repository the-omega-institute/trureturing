import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support

abbrev sig := SingleDependentReadout.signature (Σ _ : Bool, Axis) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization sig :=
  realize sig (fun _ p μ => prepared p.1 p.2 μ) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ (route : Bool) (v : Axis) (μ : ℝ), (∑ i, v i^2)=1 →
    V.readout () ⟨route,v⟩ μ = 5/9 + (if route then -2 else 2)*μ/9 ∧
    (∀ {n : ℕ} (p a b : Fin n → ℝ), (∑ i, p i)=1 → (∀ i, a i^2+b i^2=1) →
      ∀ x y : Axis, (∑ i, p i*((probeReading route (a i) (b i) x y +
        probeReading route (a i) (-(b i)) x y)/2)) = routeReading route (∑ i, p i*b i^2) x y) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ) (l r : Fin n → List Address),
      (∀ i, 0 ≤ p i) → (∑ i, p i)=1 →
      ∀ (d : Bool → ℝ), (∀ (b : Bool) (x : Axis), (∑ i, x i^2)=1 →
        frequency p l r b 1 x - frequency p l r b 0 x = d b) →
      d false*d true < 0 → min |d false| |d true| ≤ 2/9)

private def north : Axis := ![0,0,1]

private theorem unit_north : (∑ i, north i^2)=1 := by
  norm_num [north,Fin.sum_univ_three]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h false north 0 unit_north).1
  norm_num [erased,realize] at bad

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨⟨false,north⟩,0,1,?_⟩
  change prepared false north 0 ≠ prepared false north 1
  rw [(sharp_common_axis_click false north 0 unit_north).1,
    (sharp_common_axis_click false north 1 unit_north).1]
  norm_num

def evidence : Registration arena (type_of% @sharp_common_axis_click) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_common_axis_click, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def clickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_common_axis_click) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick.sharp_common_axis_click.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p μ => prepared p.1 p.2 μ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms clickRegistration

end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
