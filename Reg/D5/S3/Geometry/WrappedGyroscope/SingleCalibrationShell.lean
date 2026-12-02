import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
open _root_.D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev shellSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)
def shellActual : Realization shellSig := realize shellSig (fun _ _ x => x) (fun x => nomatch x)
def shellErased : Realization shellSig := realize shellSig (fun _ _ _ => 0) (fun x => nomatch x)
private theorem shellDependence : ObservationalDependence shellSig shellActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [shellActual,realize]

abbrev mirrorArena : Arena where
  signature := shellSig
  Law R := ∀ (N a b : ℚ), 0 < N → a^2+b^2=N →
    horizontal (R.readout () () N) a b ≠ 0 ∧ ∃ A B : ℕ → ℚ,
      (∀ k, (A k)^2+(B k)^2=N) ∧
      Tendsto (fun k => (measured N (A k) (B k):ℝ)) atTop (𝓝 (measured N a b:ℝ)) ∧
      Tendsto (fun k => (horizontal N (A k) (B k):ℝ)) atTop (𝓝 (-(horizontal N a b:ℝ)))

private theorem mirrorFails : ¬mirrorArena.Law shellErased := by
  intro h
  have bad := (h 1 1 0 (by norm_num) (by norm_num)).1
  simp [horizontal,shellErased,realize] at bad

def mirrorEvidence : Registration mirrorArena (type_of% (@mirror_sequence)) where
  actual := shellActual
  bridge := Iff.rfl
  variation := ⟨@mirror_sequence,shellErased,mirrorFails⟩
  sensitivity := SingleDependentReadout.sensitivity mirrorArena.Law shellActual shellErased mirrorFails
  dependence := shellDependence

def mirrorRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirror_sequence) (Realization shellSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell.mirror_sequence.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell.mirrorEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨mirrorArena⟩
  objectArena := .source ⟨mirrorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mirrorArena ⟨mirrorEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shellSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for N : ℚ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev inverseArena : Arena where
  signature := shellSig
  Law R := ∀ N : ℚ, 0 < N → (∃ f : ℝ → ℝ, Decodes N f) ∧ ∀ f : ℝ → ℝ, Decodes N f →
      ∀ a b : ℚ, a^2+b^2=N → ¬ ContinuousWithinAt f (shellReadings (R.readout () () N)) (measured N a b)

private theorem inverseFails : ¬inverseArena.Law shellErased := by
  intro h
  obtain ⟨f,hf⟩ := (inverse_discontinuous 1 (by norm_num)).1
  have bad := (h 1 (by norm_num)).2 f hf 1 0 (by norm_num)
  have sub : shellReadings 0 ⊆ {(0:ℝ)} := by
    rintro r ⟨a,b,_,hr⟩
    simpa [measured] using hr.symm
  have hc : ContinuousWithinAt f (shellReadings 0) 0 := continuousWithinAt_singleton.mono sub
  apply bad
  simpa [shellErased,realize,measured,fourthY] using hc

def inverseEvidence : Registration inverseArena (type_of% (@inverse_discontinuous)) where
  actual := shellActual
  bridge := Iff.rfl
  variation := ⟨@inverse_discontinuous,shellErased,inverseFails⟩
  sensitivity := SingleDependentReadout.sensitivity inverseArena.Law shellActual shellErased inverseFails
  dependence := shellDependence

def inverseRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_discontinuous) (Realization shellSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell.inverse_discontinuous.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell.inverseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shellSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for N : ℚ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.WrappedGyroscope.SingleCalibrationShell
