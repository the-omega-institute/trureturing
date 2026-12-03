import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
open _root_.D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev paritySignature := SingleDependentReadout.signature Unit (fun _ => Trial) (fun _ => ℕ)
def measured : Realization paritySignature :=
  realize paritySignature (fun _ _ p => score p) (fun e => nomatch e)
def erased : Realization paritySignature :=
  realize paritySignature (fun _ _ _ => 65) (fun e => nomatch e)

private def zeroTrial (a : Phase) : Trial := ⟨0,a,fun _ => 0⟩

private theorem constant_score (a : Phase) : score (zeroTrial a) = if a=0 then 64 else 0 := by
  classical
  change (Finset.univ.filter fun x : Word =>
    a+(∑ _i∈x,(0:Phase))=(↑(x.card%2):ℤ) • (0:Phase)).card=_
  by_cases eq : a=0 <;> simp [eq,Word]

private theorem depends : ObservationalDependence paritySignature measured := by
  intro _
  let z : Phase := ((1/2:ℝ) : Phase)
  have nz : z ≠ 0 := by
    intro hz
    have mem : (1/2:ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
    have bad := (AddCircle.coe_eq_zero_iff_of_mem_Ico mem).1 hz
    norm_num at bad
  refine ⟨(),zeroTrial 0,zeroTrial z,?_⟩
  change score (zeroTrial 0) ≠ score (zeroTrial z)
  simp [constant_score,nz]

abbrev parityArena : Arena where
  signature := paritySignature
  Law observer := ∀ (t : Trial), observer.readout () () t ≤ optimum t.contrast ∧
    ∃ f : Trial, f.contrast=t.contrast ∧ score f=optimum t.contrast

private theorem erased_fails : ¬parityArena.Law erased := by
  intro law
  have bad := (law (zeroTrial 0)).1
  change 65 ≤ optimum 0 at bad
  norm_num [optimum] at bad

def registrationEvidence : Registration parityArena (type_of% (@parity_fit_optimum)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@parity_fit_optimum, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity parityArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parity_fit_optimum) (Realization paritySignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum.parity_fit_optimum.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨parityArena⟩
  objectArena := .source ⟨parityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parityArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paritySignature (fun _ _ p => score p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of addresses matching the six-bit parity phase target.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
