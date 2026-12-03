import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.WeightedMedianAngularStability
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.WeightedMedianAngularStability
open _root_.D5.S3.Observer.Conditioning.WeightedMedianAngularStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedStep := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedStep := realize reportedStep (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedStep := realize reportedStep (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedStep measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

universe u

abbrev stabilityArena : Arena where
  signature := reportedStep
  Law observer := ∀ {ι : Type u} [Fintype ι] (r w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i) (x : ℝ),
    (∀ d : ℝ, 0 ≤ d → rightSlope r w x * d ≤ loss r w (x + observer.readout () () d) - loss r w x ∧
      leftSlope r w x * d ≤ loss r w (x - d) - loss r w x) ∧
    (∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 ≤ d → d ≤ e →
      rightSlope r w x * d = loss r w (x + d) - loss r w x ∧
      leftSlope r w x * d = loss r w (x - d) - loss r w x) ∧
    ((∀ y : ℝ, y ≠ x → loss r w x < loss r w y) ↔ 0 < rightSlope r w x ∧ 0 < leftSlope r w x)

private theorem erased_fails : ¬ stabilityArena.{u}.Law erased := by
  intro law
  let r : PUnit.{u+1} → ℝ := fun _ => 0
  let w : PUnit.{u+1} → ℝ := fun _ => 1
  have bad := ((law r w (fun _ => zero_le_one) 0).1 1 zero_le_one).1
  change rightSlope r w 0 * 1 ≤ loss r w (0 + 0) - loss r w 0 at bad
  norm_num [r, w, loss, rightSlope] at bad

def registrationEvidence : Registration stabilityArena (type_of% (@sharp_median)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_median,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity stabilityArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_median) (Realization reportedStep) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.WeightedMedianAngularStability.sharp_median.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.WeightedMedianAngularStability.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨stabilityArena⟩
  objectArena := .source ⟨stabilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stabilityArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedStep (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed step.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.WeightedMedianAngularStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.WeightedMedianAngularStability
