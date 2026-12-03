import D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout


/-! Exact source laws for Haslegrave's paired-grid and index results. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree

open LeanInformationAudit _root_.D5.S3.Combinatorics.EdgeLabeling
open HaslegraveTree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace vertex_card


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p ell => 2 * (p.2 + 1) ^ p.1 + ell) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ k r ell : ℕ, Fintype.card (Vertex k r ell) = A.readout () ⟨k, r⟩ ell

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 0 0 0
  change Fintype.card (Vertex 0 0 0) = 0 at hbad
  rw [HaslegraveTree.vertex_card] at hbad
  norm_num at hbad

private theorem law_iff : (type_of% (@HaslegraveTree.vertex_card)) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% (@HaslegraveTree.vertex_card)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveTree.vertex_card,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨⟨0, 0⟩, 0, 1, by change (2 : ℕ) ≠ 3; decide⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveTree.vertex_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.vertex_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.vertex_card.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ell => 2 * (p.2 + 1) ^ p.1 + ell) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end vertex_card

namespace sumSet_card


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ k ell => k + 1 + ell) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {k r ell : ℕ}, 0 < r → (sumSet k r ell).card = A.readout () k ell

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (k := 0) (r := 1) (ell := 0) (by decide)
  change (sumSet 0 1 0).card = 0 at hbad
  rw [HaslegraveTree.sumSet_card (by decide)] at hbad
  norm_num at hbad

private theorem law_iff : (type_of% (@HaslegraveTree.sumSet_card)) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% (@HaslegraveTree.sumSet_card)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveTree.sumSet_card,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨0, 0, 1, by change (1 : ℕ) ≠ 2; decide⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveTree.sumSet_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.sumSet_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.sumSet_card.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k ell => k + 1 + ell) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end sumSet_card

namespace walk_count_lt_vertex_card


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ k r => (2 * (2 * k * r) + 1) ^ (k - 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 5) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {k r ell : ℕ}, 0 < k → (4 * k + 1) ^ (k - 1) ≤ r →
    A.readout () k r < Fintype.card (Vertex k r ell)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (k := 1) (r := 1) (ell := 0) (by decide) (by decide)
  change 5 < Fintype.card (Vertex 1 1 0) at hbad
  rw [HaslegraveTree.vertex_card] at hbad
  omega

private theorem law_iff : (type_of% (@HaslegraveTree.walk_count_lt_vertex_card)) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% (@HaslegraveTree.walk_count_lt_vertex_card)) where
  actual := actual
  bridge := law_iff
  variation := ⟨(law_iff).mp @HaslegraveTree.walk_count_lt_vertex_card,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨2, 9, 10, by change (73 : ℕ) ≠ 81; decide⟩

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@HaslegraveTree.walk_count_lt_vertex_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.walk_count_lt_vertex_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree.walk_count_lt_vertex_card.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k r => (2 * (2 * k * r) + 1) ^ (k - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end walk_count_lt_vertex_card

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
