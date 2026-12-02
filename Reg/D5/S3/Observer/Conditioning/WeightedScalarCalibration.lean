import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.WeightedScalarCalibration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.WeightedScalarCalibration
open _root_.D5.S3.Observer.Conditioning.WeightedScalarCalibration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev reportedTolerance := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization reportedTolerance := realize reportedTolerance (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization reportedTolerance := realize reportedTolerance (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence reportedTolerance measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

universe u

abbrev calibrationArena : Arena where
  signature := reportedTolerance
  Law observer := ∀ {ι : Type u} [Nonempty ι] (c w : ι → ℝ)
    (_hw : ∀ i, 0 < w i) (_bounded : BddAbove (gaps c w)) (M : ℝ),
    (∃ k : ℝ, ∀ i, |k - c i| ≤ M * w i) ↔ sSup (gaps c w) ≤ observer.readout () () M

private theorem erased_fails : ¬ calibrationArena.{u}.Law erased := by
  intro law
  let c : PUnit.{u+1} → ℝ := fun _ => 0
  let w : PUnit.{u+1} → ℝ := fun _ => 1
  have singleton : gaps c w={0} := by simp [gaps,c,w,Set.range_const]
  have bounded : BddAbove (gaps c w) := by rw [singleton]; exact bddAbove_singleton
  have test := law c w (fun _ => zero_lt_one) bounded (-1)
  have accept : sSup (gaps c w) ≤ erased.readout () () (-1) := by
    change sSup (gaps c w) ≤ 0
    simp [singleton]
  obtain ⟨k,hk⟩ := test.mpr accept
  have bad := hk PUnit.unit
  change |k-0| ≤ -1*1 at bad
  linarith [abs_nonneg (k-0)]

def registrationEvidence : Registration calibrationArena (type_of% (@common_tolerance)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@common_tolerance,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity calibrationArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_tolerance) (Realization reportedTolerance) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.WeightedScalarCalibration.common_tolerance.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.WeightedScalarCalibration.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨calibrationArena⟩
  objectArena := .source ⟨calibrationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibrationArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reportedTolerance (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the observed tolerance.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.WeightedScalarCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.WeightedScalarCalibration
