import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

namespace Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
open _root_.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
open _root_.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open SimpleGraph LeanInformationAudit
noncomputable section

private theorem smallExact (p : Pattern) {n : Nat} (hn : n < 6) (G : SimpleGraph (Fin n)) : RestrictedExact p G := by
  intro e
  have h := Fintype.card_le_of_injective e e.injective
  simp at h
  omega

namespace One

private theorem emptyFails (p : Pattern) : ¬ RepCover p 1 [] := by
  intro h
  obtain ⟨m, hm, _⟩ := h ⊤ connected_top (smallExact _ (by decide) _)
  simp at hm

private theorem consCovers (p : Pattern) (mask : Nat) (rest : List Nat) : RepCover p 1 (mask :: rest) := by
  intro G hconn hExact
  obtain ⟨_, _, ⟨iso⟩⟩ := rep_cover_one p G hconn hExact
  have graphSubsingleton : Subsingleton (SimpleGraph (Fin 1)) :=
    SimpleGraph.subsingleton_iff.mpr inferInstance
  refine ⟨mask, List.Mem.head _, ⟨?_⟩⟩
  exact cast (congrArg (SimpleGraph.Iso G) (graphSubsingleton.elim _ _)) iso

private def coverDecision (p : Pattern) : (xs : List Nat) → Decidable (RepCover p 1 xs)
  | [] => .isFalse (emptyFails p)
  | mask :: rest => .isTrue (consCovers p mask rest)

abbrev sig : Signature := signature Pattern (fun _ => List Nat) (fun _ => Bool)
def actual : Realization sig := realize sig
  (fun _ p xs => @decide (RepCover p 1 xs) (coverDecision p xs)) (fun e => nomatch e)
def bad : Realization sig := realize sig (fun _ _ _ => false) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig
  Law R := ∀ p, R.readout () p [0] = true
private theorem rejected : ¬ arena.Law bad := fun h => Bool.false_ne_true (h .broom)

def evidence : Registration arena (type_of% (@rep_cover_one)) where
  actual := actual
  bridge := by simp [actual, realize]
  variation := ⟨by simpa [actual, realize] using rep_cover_one, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    refine ⟨.broom, [0], [], ?_⟩
    change @decide (RepCover .broom 1 [0]) (coverDecision .broom [0]) ≠
      @decide (RepCover .broom 1 []) (coverDecision .broom [])
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rep_cover_one) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.One.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.One.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p xs => @decide (RepCover p 1 xs) (coverDecision p xs)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
    definition := none
    coordinates := #[0]
    readouts := #[{path := #["body"], stateBinder := 0, functionOperand := false, stateOperand := some #["arg"], booleanPredicate := true}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end One

namespace Step
abbrev Params := Sigma fun _ : Pattern => Sigma fun _ : Nat => Sigma fun _ : List Nat => Nat
abbrev sig : Signature := signature Params (fun _ => List Nat) (fun _ => Bool)
def actual : Realization sig := realize sig (fun _ p block => checkAttachment p.1 (p.2.1 + 1) p.2.2.1 p.2.2.2 block) (fun e => nomatch e)
def bad : Realization sig := realize sig (fun _ _ _ => true) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p : Pattern} {n : Nat} {prev next : List Nat} {codes : List (List Nat)},
    0 < n → RepCover p n prev →
    prev.all (fun m => decide (m < 2 ^ (n * (n - 1) / 2))) = true →
    List.Forall₂ (fun parent block => R.readout () ⟨p, n, next, parent⟩ block = true) prev codes →
    RepCover p (n + 1) next
private theorem rejected : ¬ arena.Law bad := by
  intro h
  have c : RepCover .broom 2 [] := @h .broom 1 [0] [] [[]] (by decide) (rep_cover_one _) (by decide) (List.Forall₂.cons rfl .nil)
  obtain ⟨m, hm, _⟩ := c ⊤ connected_top (smallExact _ (by decide) _)
  simp at hm

def evidence : Registration arena (type_of% (@rep_cover_step)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rep_cover_step, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    cases role
    exact ⟨⟨.broom, 1, [1], 0⟩, [], [33], by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rep_cover_step) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.Step.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.Step.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p block => checkAttachment p.1 (p.2.1 + 1) p.2.2.1 p.2.2.2 block) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
    definition := none
    coordinates := #[0,1,3,8]
    readouts := #[{path := #["body","body","body","body","body","body","body","body","domain","fn","fn","arg","body","body","fn","arg"], stateBinder := 9, functionOperand := false, stateOperand := none, booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end Step

namespace IndependentTriple

abbrev sig : Signature := signature Nat (fun _ => Nat) (fun _ => Bool)

def actual : Realization sig :=
  realize sig (fun _ n mask => hasIndependentTriple n mask) (fun e => nomatch e)

private def bad : Realization sig :=
  realize sig (fun _ _ _ => true) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p : Pattern} {n : Nat} {masks : List Nat},
    RepCover p n masks →
    masks.all (fun mask => R.readout () n mask) = true →
    ∀ (H : SimpleGraph (Fin n)), H.Connected → RestrictedExact p H →
      ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj a c ∧ ¬ H.Adj b c

private theorem rejected : ¬ arena.Law bad := by
  intro h
  obtain ⟨a, b, _, hab, _⟩ := h (rep_cover_one .broom) rfl ⊤ connected_top
    (smallExact .broom (by decide) _)
  exact hab (Subsingleton.elim a b)

def evidence : Registration arena (type_of% (@independentTriple_of_cover)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@independentTriple_of_cover, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    cases role
    exact ⟨3, 0, 7, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@independentTriple_of_cover) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.IndependentTriple.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay.IndependentTriple.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ n mask => hasIndependentTriple n mask) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndependentTriple

end
end Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.Replay
