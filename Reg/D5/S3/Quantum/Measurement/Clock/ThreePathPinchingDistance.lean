import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance

/-! Registration of the dependence of the attained optimum on the smallest population. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance
open Matrix _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance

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
def flatReadout : Realization sig := realize sig (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    ∀ (U : unitaryGroup (Fin 3) ℂ) (p q r : ℝ), 0≤r → r≤q → q≤p → p+q+r=1 →
    IsLeast {d : ℝ | ∃ b : ℝ, ∃ x : Vec, 0≤b ∧ b≤1/3 ∧ Rephased U x ∧
      traceNorm (target p q r-model b x)/2=d} ((q-Q.readout () () r)/2) ∧
    ((∃ b : ℝ, ∃ x : Vec, 0≤b ∧ b≤1/3 ∧ Rephased U x ∧ target p q r=model b x) ↔ q=r) ∧
    (∀ b : ℝ, ∀ x : Vec, 0≤b → b≤1/3 → Rephased U x →
      (q-r)/2+|b-(q+r)/2| ≤ traceNorm (target p q r-model b x)/2)

private theorem flatReadout_fails : ¬arena.Law flatReadout := by
  intro h
  obtain ⟨b,x,_,_,_,hd⟩ := (h 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.1
  change traceNorm (target 1 0 0-model b x)/2 = (0-1:ℝ)/2 at hd
  linarith [traceNorm_nonneg (target 1 0 0-model b x)]

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp, flatReadout, flatReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨flatReadout, fun j h => (h (Subsingleton.elim j i)).elim, rfl, flatReadout_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℝ) ≠ 1
    norm_num

def distanceRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance.sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance.family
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
    owner := `D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","fn","arg","arg","fn","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.ThreePathPinchingDistance
