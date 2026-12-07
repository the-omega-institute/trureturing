import D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout


/-! Exact source laws for Haslegrave's paired-grid and index results. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore

open LeanInformationAudit _root_.D5.S3.Combinatorics.EdgeLabeling
open HaslegraveIndexCore
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace card_le_pow_diffIndex_of_root_walks

universe u
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ R => 2 * R + 1) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (root : V) (R : ℕ)
    (_ : ∀ v, ∃ p : G.Walk root v, p.length ≤ R),
    Fintype.card V ≤ (A.readout () () R) ^ diffIndex G

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let root : ULift.{u} Bool := ⟨false⟩
  let G : SimpleGraph (ULift.{u} Bool) := ⊤
  have hc := h G root 1 (by
    intro v
    by_cases hv : v = root
    · subst v
      exact ⟨.nil, by decide⟩
    · have he : G.Adj root v := Ne.symm hv
      exact ⟨.cons he .nil, by simp⟩)
  change Fintype.card (ULift.{u} Bool) ≤ 1 ^ diffIndex G at hc
  simp at hc

private theorem law_iff : (type_of% (@HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.{u})) ↔ arena.{u}.Law actual :=
  Iff.rfl

def family : Registration arena.{u} (type_of% (@HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.{u})) where
  actual := actual
  bridge := law_iff.{u}
  variation := ⟨(law_iff.{u}).mp @HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.{u},
    rejected, rejected_law.{u}⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law.{u}
  dependence := by
    intro i
    exact ⟨(), 0, 1, by change (1 : ℕ) ≠ 3; decide⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore.card_le_pow_diffIndex_of_root_walks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ R => 2 * R + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end card_le_pow_diffIndex_of_root_walks

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
