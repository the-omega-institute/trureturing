import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent family witnesses for the unused-neighbor counts in the copy criteria. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant

open _root_.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set SimpleGraph

universe u

noncomputable section

abbrev signature : Signature where
  Params := Type u
  State V := Set V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature.{u} :=
  realize signature (fun _ _ s => s.ncard) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev cycleArena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (f : Fin 8 ↪ V), (∀ i : Fin 8, G.Adj (f i) (f (i + 1))) → ∀ i : Fin 8,
    k ≤ r.readout () V (G.neighborSet (f i) \ range f) → octagonPendant k ⊑ G

abbrev pathArena : Arena where
  signature := signature.{u}
  Law r := ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} {v : V}
    (p : Fin 7 ↪ V), v ∉ range p →
    (∀ i : Fin 6, G.Adj (p i.castSucc) (p i.succ)) → G.Adj v (p 0) → G.Adj v (p 6) →
    k ≤ r.readout () V (G.neighborSet v \ range p) → octagonPendant k ⊑ G

private abbrev host : SimpleGraph (ULift.{u} (Fin 8)) := ⊤

private def cycle : Fin 8 ↪ ULift.{u} (Fin 8) := Equiv.ulift.symm.toEmbedding

private theorem no_copy : ¬ octagonPendant 1 ⊑ host.{u} := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simpa using h

private theorem rejected_cycle : ¬ cycleArena.{u}.Law rejected := by
  intro h
  apply no_copy
  refine h (G := host) (k := 1) cycle (fun i => (top_adj _ _).mpr (cycle.injective.ne ?_)) 0 le_rfl
  exact (by decide : ∀ j : Fin 8, j ≠ j + 1) i

private theorem rejected_path : ¬ pathArena.{u}.Law rejected := by
  intro h
  let p : Fin 7 ↪ ULift.{u} (Fin 8) := (Fin.succEmb 7).trans cycle
  have hv : cycle 0 ∉ range p := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero _ (cycle.injective hi)
  apply no_copy
  refine h (G := host) (k := 1) p hv (fun i => (top_adj _ _).mpr (p.injective.ne ?_))
    ((top_adj _ _).mpr (fun he => hv ⟨0, he.symm⟩))
    ((top_adj _ _).mpr (fun he => hv ⟨6, he.symm⟩)) le_rfl
  exact ne_of_lt i.castSucc_lt_succ

private theorem sensitive (law : Realization signature.{u} → Prop) (h : ¬ law rejected) :
    Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, rfl, h⟩
    intro j he
    exact (he (Subsingleton.elim _ _)).elim
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨ULift.{u} Unit, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Set (ULift.{u} Unit)).ncard ≠ ({⟨()⟩} : Set (ULift.{u} Unit)).ncard
  simp

def cycleEvidence : Registration cycleArena.{u} (type_of% @copy_of_external_neighbors.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨copy_of_external_neighbors, rejected, rejected_cycle⟩
  sensitivity := sensitive cycleArena.Law rejected_cycle
  dependence := dependence

def pathEvidence : Registration pathArena.{u} (type_of% @copy_of_seven_path.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨copy_of_seven_path, rejected, rejected_path⟩
  sensitivity := sensitive pathArena.Law rejected_path
  dependence := dependence

def cycleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@copy_of_external_neighbors.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.copy_of_external_neighbors.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant.cycleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cycleArena⟩
  objectArena := .source ⟨cycleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cycleArena ⟨cycleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def pathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@copy_of_seven_path.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.copy_of_seven_path.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant.pathEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨pathEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.OctagonPendant
