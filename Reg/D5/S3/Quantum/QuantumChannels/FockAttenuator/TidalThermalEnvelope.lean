import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope

noncomputable section

namespace Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope

open Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator
open TidalNoiseRatio TidalThermalEnvelope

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
def zeroDuration : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q :=
    (∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ y > 0, 2 * (1 - Real.exp (-y)) = y ↔ y = r) ∧
      ∀ (a x : ℝ), 0 ≤ a → a < 1 → 0 < x →
        envelope a x ≤ ratio r / (1 - a) ^ 2 ∧
        (envelope a (q.readout () () x) = ratio r / (1 - a) ^ 2 ↔ a = 0 ∧ x = r)) ∧
    (∀ a : ℝ, a < 1 → ∃ t ∈ Ioo (1 / (1 - a)) (2 / (1 - a)),
      (∀ x > 0, holdSlope x = 1 - a ↔ x = t) ∧
      (∀ x > 0, envelope a x ≤ envelope a t ∧
        (envelope a x = envelope a t ↔ x = t)))

private theorem zeroDuration_fails : ¬ arena.Law zeroDuration := by
  rintro ⟨⟨r, hr, _, hmax⟩, _⟩
  have hrPos : 0 < r := lt_trans zero_lt_one hr.1
  have hratio : 0 < ratio r :=
    div_pos (sq_pos_of_pos hrPos) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hrPos))
  have hzero := ((hmax 0 r le_rfl zero_lt_one hrPos).2).2 ⟨rfl, rfl⟩
  change envelope 0 0 = ratio r / (1 - 0) ^ 2 at hzero
  simp [envelope] at hzero
  exact hratio.ne' hzero.symm

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨TidalThermalEnvelope.classification, zeroDuration, zeroDuration_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroDuration, fun j h => (h (Subsingleton.elim j i)).elim, rfl,
        zeroDuration_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def timeRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      TidalThermalEnvelope.classification (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "arg", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope
