import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1
import Reg.Support.DependentFamily

/-! The equality classification observes the connected-set count of each input graph. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.CutVertexChains
open _root_.D5.S3.Combinatorics.Graph.UnicyclicMinimization

namespace Reg.D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1

universe u

private abbrev signature : Signature where
  Params := Type u
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => connectedSetCount G) (fun e => nomatch e)

private def zeroReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {n c : ℕ}, 3 ≤ n → 1 ≤ c → c ≤ n - 2 →
    ∃ m, IsLeast (orderedChainScores n c) m ∧ IsLeast (connectedGraphScores.{u} n c) m ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), G.Connected →
        Nat.card V = n → cutCount G = c →
        (r.readout () V G = m ↔
          ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + c = n ∧
            connectedSetCount (chain p (c - 1) q) = m ∧
            Nonempty (G ≃g chain p (c - 1) q))

private theorem zeroReadout_fails : ¬ arena.{u}.Law zeroReadout.{u} := by
  intro h
  obtain ⟨m, hchain, hgraphs, hclass⟩ := h (n := 3) (c := 1) (by decide) (by decide) (by decide)
  obtain ⟨m', hchain', _, hclass'⟩ :=
    conjecture_one.{u} (n := 3) (c := 1) (by decide) (by decide) (by decide)
  have heq := hchain'.unique hchain
  subst m'
  obtain ⟨V, _, G, hG, hV, hc, hm⟩ := hgraphs.1
  have hbad : 0 = m := (hclass V G hG hV hc).mpr ((hclass' V G hG hV hc).mp hm)
  have hpos : 0 < connectedSetCount G :=
    Finite.card_pos_iff.mpr ⟨⟨Set.univ, (SimpleGraph.induceUnivIso G).connected_iff.mpr hG⟩⟩
  omega

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  let V := ULift.{u} Bool
  let B : SimpleGraph V := ⊥
  let T : SimpleGraph V := ⊤
  refine ⟨V, B, T, ?_⟩
  change connectedSetCount B ≠ connectedSetCount T
  apply Nat.ne_of_lt
  let S := {s : Set V // (T.induce s).Connected}
  let P : S → Prop := fun s => (B.induce s.val).Connected
  have hmono (s : Set V) (h : (B.induce s).Connected) : (T.induce s).Connected :=
    h.mono (by intro a b hab; exact hab.elim)
  let equiv : {s : Set V // (B.induce s).Connected} ≃ {s : S // P s} :=
    { toFun := fun s => ⟨⟨s.val, hmono s.val s.property⟩, s.property⟩
      invFun := fun s => ⟨s.val.val, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s : S := ⟨Set.univ, (SimpleGraph.induceUnivIso T).connected_iff.mpr SimpleGraph.connected_top⟩
  have hnot : ¬ P s := by
    change ¬ (B.induce Set.univ).Connected
    rw [(SimpleGraph.induceUnivIso B).connected_iff]
    exact fun h => (SimpleGraph.not_preconnected_bot (V := V)) h.preconnected
  change Nat.card {s : Set V // (B.induce s).Connected} < Nat.card S
  rw [Nat.card_congr equiv]
  exact Finite.card_subtype_lt hnot

noncomputable def sourceRecord :
    Registration arena.{u} (type_of% (@conjecture_one.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_one.{u}, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_fails⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := dependence

noncomputable def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@conjecture_one.{u})
    (type_of% (realize signature.{u} (fun _ _ G => connectedSetCount G) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.CutVertexChains.conjecture_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1.sourceRecord
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRecord.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ G => connectedSetCount G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]
}

end Reg.D5.S3.Combinatorics.Graph.CutVertexChains.Conjecture1
