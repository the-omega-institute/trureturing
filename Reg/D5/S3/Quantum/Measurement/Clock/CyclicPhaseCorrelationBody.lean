import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody

/-! Failure of the classical endpoint criterion when one dark population is discarded. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody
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
def discardDark : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    ∀ (P U V : ℝ) (h : ℂ), Toroidal (endpoint P U V h) ↔
      0≤P ∧ 0≤U ∧ 0≤V ∧ P+U+V=1 ∧ ‖h‖^2≤P ∧ ‖h‖≤P+Real.sqrt (Q.readout () () U*V)

private theorem discardDark_fails : ¬arena.Law discardDark := by
  intro claim
  have hf : Toroidal (endpoint (1/4) (3/8) (3/8) ((1/2:ℝ):ℂ)) := by
    apply (classification ..).mpr
    norm_num [Real.sqrt_eq_cases]
  have h := (claim _ _ _ _).mp hf
  have he := h.2.2.2.2.2
  change ‖((1/2:ℝ):ℂ)‖≤1/4+Real.sqrt (0*(3/8)) at he
  norm_num at he

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification, discardDark, discardDark_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨discardDark, fun j h => (h (Subsingleton.elim j i)).elim, rfl, discardDark_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℝ) ≠ 1
    norm_num

def populationRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody.family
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
    owner := `D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","arg","arg","arg","arg","arg","arg","arg","arg","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.CyclicPhaseCorrelationBody
