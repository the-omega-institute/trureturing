import D5.S3.Combinatorics.Graph.ZeroForcing.CrossingSmallestOrder
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
import D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound observations of neighbor cardinality and prefix products. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
  (coefficient connectedForcing leafCount)
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.CrossingSmallestOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph Finset

universe u
noncomputable section

private theorem unit_sensitivity {A : Arena} (actual rejected : Realization A.signature)
    (h : ¬ A.Law rejected) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor] :
    Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, h⟩
    funext e
    exact isEmptyElim e
  · intro e
    exact isEmptyElim e

private theorem leafCount_comap {V : Type} [Fintype V] (T : SimpleGraph V) :
    leafCount (T.comap (Equiv.ulift : ULift.{u} V ≃ V)) = leafCount T := by
  let e : ULift.{u} V ≃ V := Equiv.ulift
  have h (v : ULift.{u} V) :
      Nat.card {w // (T.comap e).Adj v w} = Nat.card {w // T.Adj (e v) w} :=
    Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  exact Nat.card_congr (e.subtypeEquiv (fun v => by rw [h]))

private theorem four_or_more_leaf_witness (p n : ℕ) (hp : 4 ≤ p) (hn : p + 2 ≤ n) :
    ∃ (V : Type u) (_ : Fintype V) (T : SimpleGraph V),
      T.IsTree ∧ Fintype.card V = n ∧ leafCount T = p ∧ coefficient T p = 2 * (p - 2) := by
  obtain ⟨V, f, T, ht, hv, hl, hc⟩ := exists_double_center hp hn
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let g := T.comap e
  refine ⟨ULift.{u} V, inferInstance, g, (SimpleGraph.Iso.comap e T).isTree_iff.mpr ht,
    (Fintype.card_congr e).trans hv, (leafCount_comap T).trans hl, ?_⟩
  rw [CoefficientTransport.coefficient_iso _ _ (SimpleGraph.Iso.comap e T), hc]

abbrev leafSignature : Signature where
  Params := Σ V : Type u, V
  State vv := SimpleGraph vv.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def leafActual : Realization leafSignature.{u} :=
  realize leafSignature (fun _ vv G => Nat.card (G.neighborSet vv.2)) (fun e => nomatch e)

private def leafRejected : Realization leafSignature.{u} :=
  realize leafSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev leafArena : Arena where
  signature := leafSignature.{u}
  Law O := ∀ {V : Type u} (T : SimpleGraph V) (v : V),
    O.readout () ⟨V, v⟩ T = 1 ↔ ∃ w, T.Adj v w ∧ ∀ x, T.Adj v x → x = w

private theorem top_has_unique_neighbor :
    ∃ w, (⊤ : SimpleGraph (ULift.{u} (Fin 2))).Adj (ULift.up 0) w ∧
      ∀ x, (⊤ : SimpleGraph (ULift.{u} (Fin 2))).Adj (ULift.up 0) x → x = w := by
  refine ⟨ULift.up 1, by simp, ?_⟩
  rintro ⟨x⟩ hx
  fin_cases x <;> simp_all [top_adj]

private theorem leaf_rejected : ¬ leafArena.{u}.Law leafRejected.{u} :=
  fun h => Nat.noConfusion ((h ⊤ (ULift.up 0)).mpr top_has_unique_neighbor)

def leafFamily : Registration leafArena.{u} (type_of% @leaf_iff_unique_neighbor.{u}) where
  actual := leafActual
  bridge := Iff.rfl
  variation := ⟨leaf_iff_unique_neighbor, leafRejected, leaf_rejected⟩
  sensitivity := unit_sensitivity (A := leafArena) leafActual leafRejected leaf_rejected
  dependence := by
    intro i
    let V := ULift.{u} (Fin 2)
    let v : V := ⟨0⟩
    refine ⟨⟨V, v⟩, ⊤, ⊥, ?_⟩
    change Nat.card ((⊤ : SimpleGraph V).neighborSet v) ≠ Nat.card ((⊥ : SimpleGraph V).neighborSet v)
    rw [(leaf_iff_unique_neighbor ⊤ v).mpr top_has_unique_neighbor, neighborSet_bot]
    simp

def leafRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leaf_iff_unique_neighbor.{u}) (Realization leafSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.leaf_iff_unique_neighbor.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore.leafFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafArena.{u}⟩
  objectArena := .source ⟨leafArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leafArena.{u} ⟨leafFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafSignature.{u}
    (fun _ vv G => Nat.card (G.neighborSet vv.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev prefixSignature : Signature where
  Params := ℕ
  State p := Fin p → ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped BigOperators

def prefixActual : Realization prefixSignature :=
  realize prefixSignature (fun _ _ a => ∏ i, a i) (fun e => nomatch e)

private def prefixRejected : Realization prefixSignature :=
  realize prefixSignature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
abbrev prefixArena : Arena where
  signature := prefixSignature
  Law O := ∀ {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {p n : ℕ} (hp : 3 ≤ p) (hV : Fintype.card V = n) (hl : leafCount T = p),
    coefficient T p = p ∨
      ∃ a : Fin p → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ n + p - 2 ∧
        (univ.filter fun S : Finset V => connectedForcing T S).card ≤ O.readout () p a

private theorem prefix_rejected : ¬ prefixArena.{u}.Law prefixRejected := by
  classical
  intro h
  obtain ⟨V, f, T, ht, hv, hl, hc⟩ :=
    four_or_more_leaf_witness.{u} 5 7 (by decide) (by decide)
  rcases h ht (by decide) hv hl with he | ⟨a, _, _, hb⟩
  · rw [hc] at he
    contradiction
  · change (univ.filter fun S : Finset V => connectedForcing T S).card ≤ 0 at hb
    have hsub : coefficient T 5 ≤ (univ.filter fun S : Finset V => connectedForcing T S).card := by
      unfold coefficient
      exact card_le_card (fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2⟩)
    omega

def prefixFamily : Registration prefixArena.{u} (type_of% @tree_coefficient_or_prefix_bound.{u}) where
  actual := prefixActual
  bridge := Iff.rfl
  variation := ⟨tree_coefficient_or_prefix_bound, prefixRejected, prefix_rejected⟩
  sensitivity := unit_sensitivity (A := prefixArena) prefixActual prefixRejected prefix_rejected
  dependence := by
    intro i
    refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
    change (∏ _ : Fin 1, (0 : ℕ)) ≠ ∏ _ : Fin 1, (1 : ℕ)
    simp

def prefixRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tree_coefficient_or_prefix_bound.{u}) (Realization prefixSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.tree_coefficient_or_prefix_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore.prefixFamily
  realizationSource := none
  generated := false
  arena := .source ⟨prefixArena.{u}⟩
  objectArena := .source ⟨prefixArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source prefixArena.{u} ⟨prefixFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize prefixSignature
    (fun _ _ a => ∏ i, a i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore
