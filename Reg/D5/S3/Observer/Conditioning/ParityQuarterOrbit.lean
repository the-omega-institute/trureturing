import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ParityQuarterOrbit
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ParityQuarterOrbit
open _root_.D5.S3.Observer.Conditioning.ParityQuarterOrbit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev orbitSignature := SingleDependentReadout.signature Unit (fun _ => Trial) (fun _ => ℝ)
def measured : Realization orbitSignature :=
  realize orbitSignature (fun _ _ p => signal p) (fun e => nomatch e)
def erased : Realization orbitSignature :=
  realize orbitSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def axis : Trial := ⟨0,0⟩
private def eighth : Trial := ⟨1/8,0⟩

private theorem axis_signal : signal axis = 0 := by simp [signal,coordinate,axis]

private theorem eighth_signal : signal eighth = 1 := by
  change |((Complex.exp ((2*Real.pi*(1/8) : ℝ)*Complex.I))^2).im|=1
  rw [pow_two,← Complex.exp_add,show (((2*Real.pi*(1/8) : ℝ):ℂ)*Complex.I +
    ((2*Real.pi*(1/8) : ℝ):ℂ)*Complex.I)=((Real.pi/2 : ℝ):ℂ)*Complex.I by push_cast; ring]
  simp

private theorem depends : ObservationalDependence orbitSignature measured := by
  intro _
  refine ⟨(),axis,eighth,?_⟩
  change signal axis≠signal eighth
  rw [axis_signal,eighth_signal]
  norm_num

abbrev orbitArena : Arena where
  signature := orbitSignature
  Law observer := ∀ p : Trial, 0≤p.phase → p.phase≤1/4 →
    orbitLaw (observer.readout () ()) p

private theorem erased_fails : ¬orbitArena.Law erased := by
  intro law
  have bad := (law axis le_rfl (by norm_num [axis])).2.2.1
  change Real.arcsin 1 / (4*Real.pi) = min (0:ℝ) (1/4-0) at bad
  rw [Real.arcsin_one] at bad
  norm_num at bad

def registrationEvidence : Registration orbitArena (type_of% (@quarter_orbit_count)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@quarter_orbit_count, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity orbitArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quarter_orbit_count) (Realization orbitSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ParityQuarterOrbit.quarter_orbit_count.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ParityQuarterOrbit.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨orbitArena⟩
  objectArena := .source ⟨orbitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orbitArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ _ p => signal p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the squared unit mode at the supplied trial.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ParityQuarterOrbit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ParityQuarterOrbit
