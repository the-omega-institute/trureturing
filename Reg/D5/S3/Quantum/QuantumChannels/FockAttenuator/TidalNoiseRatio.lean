import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio

noncomputable section

namespace Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio

open Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio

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
    ∃ r ∈ Ioo (1 : ℝ) 2,
      (∀ x > 0, 2 * (1 - Real.exp (-x)) = x ↔ x = r) ∧
      (∀ x > 0, ratio x ≤ ratio r ∧ (ratio (q.readout () () x) = ratio r ↔ x = r))

private theorem zeroDuration_fails : ¬ arena.Law zeroDuration := by
  rintro ⟨r, hr, _, hmax⟩
  have hrPos : 0 < r := lt_trans zero_lt_one hr.1
  have hratio : 0 < ratio r :=
    div_pos (sq_pos_of_pos hrPos) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hrPos))
  have hzero : ratio 0 = ratio r := ((hmax r hrPos).2).2 rfl
  simp [ratio] at hzero
  exact hratio.ne' hzero.symm

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨classification, zeroDuration, zeroDuration_fails⟩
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
      classification (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio.family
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
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalNoiseRatio
