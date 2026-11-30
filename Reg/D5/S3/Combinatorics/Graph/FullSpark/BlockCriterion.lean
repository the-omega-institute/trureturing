import D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound observation of the number of selected rows. -/

namespace Reg.D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion

open LeanInformationAudit Finset
open _root_.D5.FullSpark
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u

abbrev signature : Signature where
  Params := Type u
  State V := Finset V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ I => I.card) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), (∀ v, k ≤ G.degree v) →
    (BlockInequalities G k ↔ ∃ I : Finset V,
      R.readout () V I = Fintype.card V - k ∧ AdmissibleRows G k I)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 0)
  have hz : BlockInequalities (⊥ : SimpleGraph V) 0 := by
    intro blocks _ _ _
    simp
  obtain ⟨_, hf, _⟩ := (h (⊥ : SimpleGraph V) 0 (fun _ => Nat.zero_le _)).mp hz
  change 1 = Fintype.card V - 0 at hf
  simp [V] at hf

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨ULift.{u} Unit, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Finset (ULift.{u} Unit)).card ≠ ({⟨()⟩} : Finset (ULift.{u} Unit)).card
  simp

def evidence : Registration arena.{u}
    (type_of% (@block_inequalities_iff_admissible_rows.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@block_inequalities_iff_admissible_rows.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@block_inequalities_iff_admissible_rows.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.FullSpark.block_inequalities_iff_admissible_rows.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ I => I.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev RowParameters := Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
  Σ G : SimpleGraph V, DecidableRel G.Adj

abbrev rowSignature : Signature where
  Params := RowParameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actualRow : Realization rowSignature.{u} :=
  realize rowSignature (fun _ p v => @closedRow _ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 v)
    (fun e => nomatch e)

private def rejectedRow : Realization rowSignature.{u} :=
  realize rowSignature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev rowArena : Arena where
  signature := rowSignature.{u}
  Law R := ∀ {V : Type u} [fV : Fintype V] [dV : DecidableEq V]
    (G : SimpleGraph V) [dG : DecidableRel G.Adj] (v : V),
    (R.readout () ⟨V, fV, dV, G, dG⟩ v).card = G.degree v + 1

private theorem rejected_row_law : ¬ rowArena.{u}.Law rejectedRow := by
  classical
  intro h
  have hv := h (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩
  change 0 = _ + 1 at hv
  omega

private theorem row_dependence : ObservationalDependence rowSignature.{u} actualRow := by
  classical
  intro _
  let V := ULift.{u} Bool
  refine ⟨⟨V, inferInstance, inferInstance, ⊥, inferInstance⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change closedRow (⊥ : SimpleGraph V) ⟨false⟩ ≠ closedRow (⊥ : SimpleGraph V) ⟨true⟩
  simp [closedRow, V]

def rowEvidence : Registration rowArena.{u} (type_of% (@closedRow_card.{u})) where
  actual := actualRow
  bridge := Iff.rfl
  variation := ⟨@closedRow_card.{u}, rejectedRow, rejected_row_law⟩
  sensitivity := ⟨fun i => ⟨rejectedRow, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_row_law⟩, fun e => nomatch e⟩
  dependence := row_dependence

def rowRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@closedRow_card.{u}) (Realization rowSignature.{u}) Unit Unit where
  unitName := `D5.FullSpark.closedRow_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion.rowEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨rowEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature
    (fun _ p v => @closedRow _ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion
