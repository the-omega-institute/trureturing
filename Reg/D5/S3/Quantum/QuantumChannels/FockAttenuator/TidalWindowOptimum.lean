import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum

noncomputable section

namespace Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum

open Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum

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
def discardTransfer : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q :=
    ∀ {A B : ℝ}, 0 < A → 0 < B →
      StrictConvexOn ℝ (Ioi 0) (threshold (q.readout () () A) B) ∧
      (∀ S : Set ℝ, Convex ℝ S → S ⊆ Ioi 0 → ∀ x y : ℝ, x ∈ S → y ∈ S →
        IsMinOn (threshold A B) S x → IsMinOn (threshold A B) S y → x = y) ∧
      (∀ L : ℝ, 0 < L → ∃ x ∈ Ioc 0 L, IsMinOn (threshold A B) (Ioc 0 L) x)

private theorem discardTransfer_fails : ¬arena.Law discardTransfer := by
  intro h
  have hconv := (h (A := 1) (B := 1) (by norm_num) (by norm_num)).1
  change StrictConvexOn ℝ (Ioi 0) (threshold 0 1) at hconv
  have hx : (1 : ℝ) ∈ Ioi 0 := by norm_num
  have hy : (2 : ℝ) ∈ Ioi 0 := by norm_num
  have ha : 0 < (1 / 2 : ℝ) := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hconv.2 hx hy (by norm_num) ha ha hsum
  simp [threshold, transmission] at hlt

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification, discardTransfer, discardTransfer_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨discardTransfer, fun j h => (h (Subsingleton.elim j i)).elim, rfl,
        discardTransfer_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def transferRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum
