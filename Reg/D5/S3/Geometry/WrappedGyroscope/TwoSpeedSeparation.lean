import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
open _root_.D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Real

abbrev sig : Signature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization sig := realize sig (fun _ _ x => x) (fun x => nomatch x)
def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun x => nomatch x)

private theorem pointerDependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [actual,realize]

abbrev minimaxArena : Arena where
  signature := sig
  Law R := ∀ g h η : ℝ, IsLeast (Set.range fun δ : ℝ => separation δ g h η)
    (dist (((R.readout () () h) * η : ℝ) : Real.Angle) 0 / 2)

private theorem minimaxFails : ¬ minimaxArena.Law erased := by
  intro law
  have original := two_speed_minimax 0 1 π
  have equality := (law 0 1 π).unique original
  have pos : 0 < dist (π : Real.Angle) 0 := dist_pos.mpr Real.Angle.pi_ne_zero
  rw [dist_zero_right] at pos
  simp [erased,realize] at equality
  linarith

abbrev antipodesArena : Arena where
  signature := sig
  Law R := ∀ g η : ℝ, (∃ k : ℤ, 2 * η = (2 * (k : ℝ) + 1) * π) →
    (∀ δ, readout δ g η - readout δ (R.readout () () g + 2) η = (π : Real.Angle)) ∧
      IsLeast (Set.range fun δ : ℝ => separation δ g 2 η) (π / 2)

private theorem antipodesFail : ¬ antipodesArena.Law erased := by
  intro law
  have oddTurn : ∃ k : ℤ, 2 * (π / 2) = (2 * (k : ℝ) + 1) * π := ⟨0,by push_cast; ring⟩
  have collapse := (law 2 (π / 2) oddTurn).1 0
  have bogus : (0 : Real.Angle) = π := by simpa [erased,realize] using collapse
  exact Real.Angle.pi_ne_zero bogus.symm

def evidenceMinimax : Registration minimaxArena (type_of% (@two_speed_minimax)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_speed_minimax,erased,minimaxFails⟩
  sensitivity := SingleDependentReadout.sensitivity minimaxArena.Law actual erased minimaxFails
  dependence := pointerDependence

def registrationMinimax : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_speed_minimax) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation.two_speed_minimax.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation.evidenceMinimax
  realizationSource := none
  generated := false
  arena := .source ⟨minimaxArena⟩
  objectArena := .source ⟨minimaxArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimaxArena ⟨evidenceMinimax⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","fn","arg","fn","arg","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def evidenceAntipodes : Registration antipodesArena (type_of% (@odd_quarter_turn_antipodes)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_quarter_turn_antipodes,erased,antipodesFail⟩
  sensitivity := SingleDependentReadout.sensitivity antipodesArena.Law actual erased antipodesFail
  dependence := pointerDependence

def registrationAntipodes : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_quarter_turn_antipodes) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation.odd_quarter_turn_antipodes.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation.evidenceAntipodes
  realizationSource := none
  generated := false
  arena := .source ⟨antipodesArena⟩
  objectArena := .source ⟨antipodesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source antipodesArena ⟨evidenceAntipodes⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","body","fn","arg","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
