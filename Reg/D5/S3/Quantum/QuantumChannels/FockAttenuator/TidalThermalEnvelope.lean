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
        (envelope a x = ratio r / (1 - a) ^ 2 ↔ a = 0 ∧ x = r)) ∧
    (∀ a : ℝ, a < 1 → ∃ t ∈ Ioo (1 / (1 - a)) (2 / (1 - a)),
      (∀ x > 0, holdSlope x = 1 - a ↔ x = t) ∧
      (∀ x > 0, envelope a x ≤ envelope a t ∧
        (envelope a (q.readout () () x) = envelope a t ↔ x = t)))

private theorem zeroDuration_fails : ¬ arena.Law zeroDuration := by
  rintro ⟨_, hmax⟩
  obtain ⟨t, ht, _, htmax⟩ := hmax (1 / 2) (by norm_num)
  have htPos : 0 < t := (by norm_num : (0 : ℝ) < 1 / (1 - 1 / 2)).trans ht.1
  have hpositive : 0 < envelope (1 / 2) t :=
    div_pos (mul_pos (sq_pos_of_pos htPos) (Real.exp_pos _))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos htPos)))
  have hzero := ((htmax t htPos).2).2 rfl
  change envelope (1 / 2) 0 = envelope (1 / 2) t at hzero
  have hzeroDuration : envelope (1 / 2) 0 = 0 := by simp [envelope]
  exact hpositive.ne' (hzero.symm.trans hzeroDuration)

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
      path := #["arg", "body", "body", "arg", "body", "arg", "arg", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalThermalEnvelope
