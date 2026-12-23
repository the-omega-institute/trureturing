import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin
import Reg.Support.DependentFamily
import Batteries.Tactic.OpenPrivate

/-! The left minimum score is observed in the complete published comparison. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open DubinskyChaoMassriTaubin SimpleGraph LeanInformationAudit
open private mstci_tree mstci_attained spanning_tree_bound from D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin

namespace Reg.D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin

universe u v

noncomputable section

abbrev Inputs := Σ V : Type u, Fintype V

abbrev signature : Signature where
  Params := Inputs.{u}
  State P := SimpleGraph P.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ P G => @mstci P.1 P.2 G) (fun a => nomatch a)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {W : Type v} [fV : Fintype V] [_fW : Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
    NuRegular G → H.Connected → Fintype.card V = Fintype.card W →
    G.edgeSet.ncard = H.edgeSet.ncard →
    R.readout () ⟨V, fV⟩ G ≤ mstci H

private theorem one_regular {A : Type*} [Fintype A] [Subsingleton A] (a : A) :
    NuRegular (starGraph a) :=
  ⟨a, isUniversal_starGraph_self, fun x hx => (hx (Subsingleton.elim x a)).elim⟩

private theorem one_no_edges {A : Type*} [Subsingleton A] (G : SimpleGraph A) :
    G.edgeSet = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have he : a = b := Subsingleton.elim a b
    subst b
    simp

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  let a : ULift.{u} Unit := ⟨()⟩
  let b : ULift.{v} Unit := ⟨()⟩
  have hle := h (starGraph a) (starGraph b)
    (one_regular a) (connected_starGraph b)
    (by simp) (by simp [one_no_edges])
  change 1 ≤ mstci (starGraph b) at hle
  rw [mstci_tree (isTree_starGraph b)] at hle
  exact (Nat.not_succ_le_zero 0) hle

private theorem complete_positive :
    0 < mstci (⊤ : SimpleGraph (ULift.{u} (Fin 4))) := by
  classical
  let K : SimpleGraph (ULift.{u} (Fin 4)) := ⊤
  obtain ⟨S, hs⟩ := mstci_attained (G := K)
    (by exact SimpleGraph.connected_top)
  have hb := spanning_tree_bound S
  have hK : K.edgeSet.ncard = 6 := by
    have hc : (⊤ : SimpleGraph (ULift.{u} (Fin 4))).edgeFinset.card = 6 := by
      rw [card_edgeFinset_top_eq_card_choose_two]
      simp
      decide
    simpa only [K, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using hc
  let : Fintype K.edgeSet := Fintype.ofFinite _
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hK, hs] at hb
  have horder : Fintype.card (ULift.{u} (Fin 4)) - 1 = 3 := by simp
  rw [horder] at hb
  exact lt_of_lt_of_le (by decide) hb

def familyRegistration :
    _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena.{u, v} (type_of% (@result.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro a
      exact nomatch a
  dependence := by
    intro i
    let a : ULift.{u} (Fin 4) := ⟨0⟩
    refine ⟨⟨ULift.{u} (Fin 4), inferInstance⟩,
      ⊤, starGraph a, ?_⟩
    change mstci (⊤ : SimpleGraph (ULift.{u} (Fin 4))) ≠ mstci (starGraph a)
    rw [mstci_tree (isTree_starGraph a)]
    exact Nat.ne_of_gt complete_positive

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u, v}) (Realization signature.{u}) Unit Unit where
  unitName := `DubinskyChaoMassriTaubin.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨familyRegistration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ P G => @mstci P.1 P.2 G)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.SpanningCycleIntersection.DubinskyChaoMassriTaubin
