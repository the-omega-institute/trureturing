import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast

/-! Registration of the dependence on the attained first interference probability. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast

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
def flatReadout : Realization sig := realize sig (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      (a b : Branch E F), weight a + weight b = 1 →
        |readout a - readout b| ≤ 1 - (Real.sqrt (probU a b) - Real.sqrt (probV a b))^2) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      ∃ a b : Branch ℝ ℝ, weight a = 1/2 ∧ weight b = 1/2 ∧ readout a + readout b = 0 ∧
        probU a b = Q.readout () () p ∧ probV a b = q ∧ readout a - readout b = 1 - (Real.sqrt p - Real.sqrt q)^2)

private theorem flatReadout_fails : ¬arena.Law flatReadout := by
  intro h
  obtain ⟨a,b,_,_,_,hx,_,_⟩ := h.2 0 0 (by norm_num) (by norm_num) (by norm_num)
  change ‖a.u‖^2 + ‖b.u‖^2 = (-1:ℝ) at hx
  nlinarith [sq_nonneg ‖a.u‖, sq_nonneg ‖b.u‖]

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

def tagRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@sharp) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast.sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast.family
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
    owner := `D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg","body","body","body","body","body","arg","body","arg","body","arg","arg","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast
