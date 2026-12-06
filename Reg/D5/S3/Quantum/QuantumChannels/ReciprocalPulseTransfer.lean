import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer

noncomputable section
namespace Reg.D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer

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
def negativeRate : Realization sig := realize sig (fun _ _ _ => (-1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q := ∀ (b s u : ℝ), 0≤b → b≤1 → 0≤u → u≤1 →
    IsLeast (attainable b s (Q.readout () () u)) (lower b s u) ∧
      ∀ P Q : Pulse, flip P*flip Q=u → ((ptChoi b s P Q).det=lower b s u ↔
        u=0 ∨ b=1/2 ∨ flip P=1 ∨ ((b=0 ∨ b=1) ∧ s=0))

private theorem negativeRate_fails : ¬arena.Law negativeRate := by
  intro h
  obtain ⟨P,Q,rate,_⟩ := (h 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.1
  change flip P*flip Q=(-1:ℝ) at rate
  have hpos : 0≤flip P*flip Q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@least_split, negativeRate, negativeRate_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨negativeRate, fun j h => (h (Subsingleton.elim j i)).elim, rfl, negativeRate_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    have h : (0:ℝ) = 1 := equal
    norm_num at h

def pulseRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@least_split) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer.least_split.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer.family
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
    owner := `D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer
