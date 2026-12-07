import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ParityPrimeModeReadout
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ParityPrimeModeReadout
open _root_.D5.S3.Observer.Conditioning.ParityPrimeModeReadout
open _root_.D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev modeSignature := SingleDependentReadout.signature Unit (fun _ => Mode) (fun _ => ℝ)
def measured : Realization modeSignature :=
  realize modeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization modeSignature :=
  realize modeSignature (fun _ _ _ => 1/2) (fun e => nomatch e)

private def zeroPhase : Mode := ⟨Real.exp (Real.pi/4),⟨1/2,0⟩,0⟩
private def eighthPhase : Mode := ⟨Real.exp (Real.pi/4),⟨1/2,1⟩,0⟩

private theorem zeroSucceeds : succeeds (turn zeroPhase) 0 := by
  have hz : turn zeroPhase=0 := by simp [turn,zeroPhase]
  rw [hz]
  exact ((parity_phase_diagram 0).1 0).mpr
    (by norm_num [bands,Set.mem_Icc]) |>.2

private theorem eighthFails : ¬succeeds (turn eighthPhase) 0 := by
  have hx : turn eighthPhase=1/8 := by
    change Int.fract (1*Real.log (Real.exp (Real.pi/4))/(2*Real.pi))=1/8
    rw [Real.log_exp,one_mul,show Real.pi/4/(2*Real.pi)=1/8 by field_simp [Real.pi_ne_zero]; ring]
    norm_num [Int.fract]
  rw [hx]
  intro hits
  have band := ((parity_phase_diagram 0).1 (1/8)).mp
    ⟨by norm_num [Set.mem_Icc],hits⟩
  norm_num [bands] at band

private theorem depends : ObservationalDependence modeSignature measured := by
  intro _
  refine ⟨(),zeroPhase,eighthPhase,?_⟩
  change observed zeroPhase ≠ observed eighthPhase
  intro eq
  have yes := (prime_mode_parity_criterion zeroPhase (Real.exp_pos _) rfl).mp zeroSucceeds
  change accepted 0 (observed zeroPhase) at yes
  rw [eq] at yes
  exact eighthFails ((prime_mode_parity_criterion eighthPhase (Real.exp_pos _) rfl).mpr yes)

abbrev modeArena : Arena where
  signature := modeSignature
  Law observer := ∀ p : Mode, 0<p.base → p.argument.re=1/2 →
    (succeeds (turn p) p.radius ↔ accepted p.radius (observer.readout () () p))

private theorem erased_fails : ¬modeArena.Law erased := by
  intro law
  have bad := (law zeroPhase (Real.exp_pos _) rfl).mp zeroSucceeds
  change accepted 0 (1/2) at bad
  norm_num [accepted,bandsOnCoordinate] at bad

def registrationEvidence : Registration modeArena (type_of% (@prime_mode_parity_criterion)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@prime_mode_parity_criterion, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity modeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_mode_parity_criterion) (Realization modeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ParityPrimeModeReadout.prime_mode_parity_criterion.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ParityPrimeModeReadout.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨modeArena⟩
  objectArena := .source ⟨modeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source modeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the real component of the normalized mode.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ParityPrimeModeReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ParityPrimeModeReadout
