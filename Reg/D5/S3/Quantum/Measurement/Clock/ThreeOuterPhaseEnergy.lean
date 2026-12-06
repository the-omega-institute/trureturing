import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy

/-! Dependence of the attained imbalance on the measured bright radius. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy
open Complex

abbrev sig : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def impossibleRadius : Realization sig := realize sig (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    ∀ (x : ℝ), 0≤x → x≤1 →
    (∃ z : Triple, (∀ j,‖z j‖=1) ∧ mean z=(x:ℂ) ∧ |‖dark 1 z‖-‖dark (-1) z‖|=1-Q.readout () () x) ∧
    (∀ z : Triple, (∀ j,‖z j‖=1) → |‖dark 1 z‖-‖dark (-1) z‖|≤1-‖mean z‖) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ i,0≤w i) →
      ∀ z : ι → Triple, (∀ i j,‖z i j‖=1) → ∀ ref : ι → ℂ, (∀ i,‖ref i‖=1) →
        |rms w (fun i => dark 1 (z i))-rms w (fun i => dark (-1) (z i))|≤
          rms w (fun i => mean (z i)-ref i))

private theorem impossibleRadius_fails : ¬arena.Law impossibleRadius := by
  intro h
  obtain ⟨z,_,_,habs⟩ := (h 1 (by norm_num) (by norm_num)).1
  change |‖dark 1 z‖-‖dark (-1) z‖|=1-(2:ℝ) at habs
  linarith [abs_nonneg (‖dark 1 z‖-‖dark (-1) z‖)]

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp, impossibleRadius, impossibleRadius_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨impossibleRadius, fun j h => (h (Subsingleton.elim j i)).elim, rfl, impossibleRadius_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℝ) ≠ 1
    norm_num

def energyRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy.sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","body","arg","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.ThreeOuterPhaseEnergy
