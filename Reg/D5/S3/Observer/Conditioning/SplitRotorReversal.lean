import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SplitRotorReversal
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SplitRotorReversal
open _root_.D5.S3.Observer.Conditioning.SplitRotorReversal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev rotorSignature := SingleDependentReadout.signature Menu (fun menu => Fin menu.1 → ℤ) (fun _ => ℝ)
def measured : Realization rotorSignature :=
  realize rotorSignature (fun _ menu n => reading menu n) (fun e => nomatch e)
def erased : Realization rotorSignature :=
  realize rotorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def onePort : Menu := ⟨1,fun _ => ⟨1,2⟩⟩
private def noPorts : Menu := ⟨0,Fin.elim0⟩

private theorem depends : ObservationalDependence rotorSignature measured := by
  intro _
  refine ⟨onePort,0,1,?_⟩
  change reading onePort 0 ≠ reading onePort 1
  have z : code onePort.2 0 = ⟨1,0⟩ := by decide
  have p : code onePort.2 1 = ⟨1,2⟩ := by decide
  have m : code onePort.2 (-(1 : Fin onePort.1 → ℤ)) = ⟨1,-2⟩ := by decide
  simp only [reading,throat,phase,neg_zero,z,p,m,GaussianInt.toComplex_def₂]
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]

abbrev rotorArena : Arena where
  signature := rotorSignature
  Law observer := ∀ (menu : Menu) (n m : Fin menu.1 → ℤ), Split menu.2 →
    (observer.readout () menu n = reading menu m ↔ n=m ∨ n= -m)

private theorem erased_fails : ¬rotorArena.Law erased := by
  intro law
  have hs : Split noPorts.2 := by constructor <;> intro i <;> exact Fin.elim0 i
  have bad := (law noPorts 0 0 hs).mpr (Or.inl rfl)
  change (0:ℝ) = reading noPorts 0 at bad
  norm_num [reading,noPorts,throat,phase,code] at bad

def registrationEvidence : Registration rotorArena (type_of% (@same_throat_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@same_throat_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity rotorArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_throat_iff) (Realization rotorSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SplitRotorReversal.same_throat_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SplitRotorReversal.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rotorArena⟩
  objectArena := .source ⟨rotorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotorArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotorSignature (fun _ menu n => reading menu n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the unsigned real throat reading of the first signed rotor count vector.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SplitRotorReversal
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SplitRotorReversal
