import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PhaseApertureStability
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PhaseApertureStability
open _root_.D5.S3.Observer.Conditioning.PhaseApertureStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedThreshold := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedThreshold := realize reportedThreshold (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedThreshold := realize reportedThreshold (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedThreshold measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

universe u

abbrev apertureArena : Arena where
  signature := reportedThreshold
  Law observer := ∀ {ι : Type u} [Fintype ι] (P : CircleLaw ι) (a b e f t c d s : ℝ)
    (_anchor : a^2+b^2=1) (_winner : e^2+f^2=1) (_trial : c^2+d^2=1)
    (_positive : 0<t) (_mass : 0<tiltMass P a b)
    (_mx : tiltX P a b = tiltMass P a b*t*e) (_my : tiltY P a b = tiltMass P a b*t*f)
    (_cover : ∀ i, 0<P.w i → s≤c*P.x i+d*P.y i),
    t/2*((c-e)^2+(d-f)^2) ≤ t-observer.readout () () s ∧
    (t/2*((c-e)^2+(d-f)^2)=t-s ↔
      ∀ i, 0<P.w i → (P.x i=a ∧ P.y i=b) ∨ c*P.x i+d*P.y i=s) ∧
    (t≤s → c=e ∧ d=f)

private theorem erased_fails : ¬ apertureArena.{u}.Law erased := by
  intro law
  let P : CircleLaw PUnit.{u+1} := {
    x := fun _ => 1
    y := fun _ => 0
    w := fun _ => 1
    nonneg := fun _ => zero_le_one
    total := by simp
    circle := fun _ => by norm_num }
  have bad := (law P (-1) 0 1 0 1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num [tiltMass,avg,P]) (by norm_num [tiltX,tiltMass,avg,P])
    (by norm_num [tiltY,tiltMass,avg,P]) (by intro i _; norm_num [P])).1
  change (1:ℝ)/2*((-1-1)^2+(0-0)^2) ≤ 1-0 at bad
  norm_num at bad

def registrationEvidence : Registration apertureArena (type_of% (@sharp_center_bound)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_center_bound,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity apertureArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_center_bound) (Realization reportedThreshold) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PhaseApertureStability.sharp_center_bound.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PhaseApertureStability.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨apertureArena⟩
  objectArena := .source ⟨apertureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source apertureArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedThreshold (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the projected covering threshold.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PhaseApertureStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PhaseApertureStability
