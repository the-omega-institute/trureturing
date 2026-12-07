import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PhaseEndpointConcentration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
universe u

namespace Reg.D5.S3.Observer.Conditioning.PhaseEndpointConcentration
open _root_.D5.S3.Observer.Conditioning.PhaseEndpointConcentration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedConstant := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedConstant := realize reportedConstant (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedConstant := realize reportedConstant (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedConstant measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

abbrev concentrationArena : Arena where
  signature := reportedConstant
  Law observer := ∀ {ι : Type u} [Fintype ι] (w X Y S : ι → ℝ) (h y C : ℝ)
    (_hh : 0 < h) (_hy : h^2 + y^2 = 1) (_hw : ∀ i, 0 ≤ w i)
    (_unit : ∀ i, 0 < w i → (X i)^2 + (Y i)^2 = 1)
    (_side : ∀ i, 0 < w i → X i = S i * |X i|),
    ((∀ u v : ℝ, u^2+v^2=1 → cost h y u v ≤ C*(v-y)^2) ↔
      2 ≤ observer.readout () () C*(1-|y|)) ∧
    (1-|y|)*(∑ i, w i * cost h y (X i) (Y i)) ≤ 2*∑ i, w i*(Y i-y)^2 ∧
    2*h*(h*(∑ i, w i*S i) - ∑ i, w i*X i) =
      2*y*(∑ i, w i*S i*(Y i-y)) + ∑ i, w i*S i*cost h y (X i) (Y i)

private theorem erased_fails : ¬ concentrationArena.{u}.Law erased := by
  intro law
  let w : ULift.{u} Unit → ℝ := fun _ => 1
  let Y : ULift.{u} Unit → ℝ := fun _ => 0
  have hh : (0:ℝ)<1 := by norm_num
  have hy : (1:ℝ)^2+0^2=1 := by norm_num
  have hw : ∀ i, 0≤w i := fun _ => by norm_num [w]
  have unit : ∀ i, 0<w i → (w i)^2+(Y i)^2=1 := fun _ _ => by norm_num [w,Y]
  have side : ∀ i, 0<w i → w i=w i*|w i| := fun _ _ => by norm_num [w]
  have trueBound := (sharp_stability w w Y w 1 0 2 hh hy hw unit side).1.mpr (by norm_num)
  have falseBound := (law w w Y w 1 0 2 hh hy hw unit side).1.mp trueBound
  change (2:ℝ) ≤ 0*(1-|0|) at falseBound
  norm_num at falseBound

def registrationEvidence : Registration concentrationArena.{u} (type_of% (@sharp_stability)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_stability,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity concentrationArena.{u}.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_stability) (Realization reportedConstant) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseEndpointConcentration.sharp_stability.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseEndpointConcentration.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨concentrationArena⟩
  objectArena := .source ⟨concentrationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source concentrationArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedConstant (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the tested concentration constant.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseEndpointConcentration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PhaseEndpointConcentration
