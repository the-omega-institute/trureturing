import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail

noncomputable section

namespace Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature := realize signature (fun _ _ x => x) (fun e => nomatch e)
def discardCoherence : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q :=
    ∀ (η n v : ℝ) (_ : 0 ≤ n) (_ : 0 ≤ η) (_ : η ≤ 1) (_ : v ^ 2 ≤ 1),
      (∀ m : ℕ, (∃ u w : ℝ, quadratic η n v m u w < 0) ↔
          (m = 0 ∨ 0 < n) ∧ n * (1 + n - η) + η * (m : ℝ) * (1 - v ^ 2) < v ^ 2 * η) ∧
      (∀ k : ℕ, (∃ u w : Fin (k + 1) → ℝ,
          (∑ m : Fin (k + 1), quadratic η n v m (u m) (w m)) < 0) ↔
          n * (1 + n - η) < (q.readout () () v) ^ 2 * η)

private theorem discardCoherence_fails : ¬arena.Law discardCoherence := by
  intro h
  have witness := (classification 1 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 0 |>.mpr (by norm_num)
  have contradiction := (h 1 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 0 |>.mp witness
  change (0 : ℝ) * (1 + 0 - 1) < 0 ^ 2 * 1 at contradiction
  norm_num at contradiction

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification, discardCoherence, discardCoherence_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨discardCoherence, fun j h => (h (Subsingleton.elim j i)).elim, rfl,
        discardCoherence_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def coherenceRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","body","arg","arg","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail
