import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.OddSineClockDrift
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.OddSineClockDrift
open _root_.D5.S3.Observer.Conditioning.OddSineClockDrift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev spectrumSignature := SingleDependentReadout.signature ℕ
  (fun n => (Fin n → ℝ) × (Fin n → ℝ)) (fun _ => ℕ → ℝ)
def measured : Realization spectrumSignature :=
  realize spectrumSignature (fun _ _ p => spectrum p) (fun e => nomatch e)
def erased : Realization spectrumSignature :=
  realize spectrumSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def unitGap : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => Real.pi/2, fun _ => 1)
private def nullGap : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => Real.pi/2, fun _ => 0)

private theorem depends : ObservationalDependence spectrumSignature measured := by
  intro _
  refine ⟨1, nullGap, unitGap, ?_⟩
  change spectrum nullGap ≠ spectrum unitGap
  intro eq
  have h := congrFun eq 0
  norm_num [_root_.D5.S3.Observer.Conditioning.OddSineClockDrift.spectrum, reading, harmonic, nullGap, unitGap, Real.sin_pi_div_two] at h

abbrev spectrumArena : Arena where
  signature := spectrumSignature
  Law observer := ∀ {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)),
    Function.Injective (fun i => 2*Real.cos (2*p.1 i)) → (∀ i, Real.sin (p.1 i) ≠ 0) →
    ((∀ j : Fin n, observer.readout () n p j = 0) ↔ p.2=0)

private theorem erased_fails : ¬ spectrumArena.Law erased := by
  intro law
  have h := (law unitGap (fun _ _ _ => Subsingleton.elim _ _) (by simp [unitGap])).1 (fun _ => rfl)
  have impossible := congrFun h 0
  norm_num [unitGap] at impossible

def registrationEvidence : Registration spectrumArena (type_of% (@silent_iff_zero)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@silent_iff_zero, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity spectrumArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@silent_iff_zero) (Realization spectrumSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.OddSineClockDrift.silent_iff_zero.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.OddSineClockDrift.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectrumArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrumSignature (fun _ _ p => spectrum p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the collected spectrum of the joint angle and flux array.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.OddSineClockDrift
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","body","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.OddSineClockDrift
