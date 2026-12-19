import D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source registration for the blocked-insertion characterization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LadderBlockedFour (Blocked BlockedPath blocked_iff_path_of_degree_le_three)

universe u

private abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State V := Finset V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ V := Finset V
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ T => T) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) {T : Finset V} {w : V}
    [Fintype (G.neighborSet w)], T.card = 4 →
    ¬ (G.induce (↑T : Set V)).Connected → w ∉ T → G.CliqueFree 3 →
    G.degree w ≤ 3 → (Blocked G (R.readout () V T) w ↔ BlockedPath G T w)

private abbrev arena : Arena := ⟨signature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@blocked_iff_path_of_degree_le_three.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  let V := ULift.{u} (Fin 5)
  let G : SimpleGraph V := ⊥
  let T : Finset V := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
  let w : V := ⟨4⟩
  let : Fintype (G.neighborSet w) := Fintype.ofFinite _
  have disconnected : ¬ (G.induce (↑T : Set V)).Connected := by
    change ¬ ((⊥ : SimpleGraph V).induce (↑T : Set V)).Connected
    rw [SimpleGraph.induce_bot]
    intro hc
    have he := SimpleGraph.reachable_bot.mp
      (hc.preconnected ⟨⟨0⟩, by decide⟩ ⟨⟨1⟩, by decide⟩)
    exact (by decide : (⟨0⟩ : V) ≠ ⟨1⟩) (congrArg Subtype.val he)
  have triangleFree : G.CliqueFree 3 := by
    change (⊥ : SimpleGraph V).CliqueFree 3
    exact SimpleGraph.cliqueFree_bot (by decide)
  have degreeBound : G.degree w ≤ 3 := by
    change (⊥ : SimpleGraph V).degree w ≤ 3
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_bot, Finset.card_empty]
    decide
  have path := (@h V inferInstance G T w inferInstance (by decide) disconnected
    (by decide) triangleFree degreeBound).mp (by simp [rejected, Blocked, realize])
  obtain ⟨_, _, _, _, _, _, _, hAdj, _⟩ := path
  exact hAdj

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨ULift.{u} (Fin 5), ∅, {⟨0⟩}, ?_⟩
  change (∅ : Finset (ULift.{u} (Fin 5))) ≠ {⟨0⟩}
  decide

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% (@blocked_iff_path_of_degree_le_three.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@blocked_iff_path_of_degree_le_three.{u}),
    rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@blocked_iff_path_of_degree_le_three.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `LadderBlockedFour.blocked_iff_path_of_degree_le_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut4Obstructions
