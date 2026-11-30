import D5.S3.Combinatorics.Graph.FullSpark.MinimumRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Field.Rat

/-! Source-bound observations of the feasible ranks as the graph varies. -/

namespace Reg.D5.S3.Combinatorics.Graph.FullSpark.MinimumRank

open LeanInformationAudit Finset
open _root_.D5.FullSpark
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u w

set_option linter.checkUnivs false in
abbrev Parameters := Σ V : Type u, Σ _ : Fintype V, Σ K : Type w, Field K

abbrev signature : Signature where
  Params := Parameters.{u, w}
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, w} :=
  realize signature (fun _ p G => @feasibleRanks _ p.2.1 G _ p.2.2.2)
    (fun e => nomatch e)

def rejected : Realization signature.{u, w} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u, w} actual := by
  classical
  intro _
  let V := ULift.{u} (Fin 2)
  let K := ULift.{w} ℚ
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  have hab : a ≠ b := by decide
  have hz : 0 ∈ feasibleRanks (⊥ : SimpleGraph V) K := by
    refine ⟨0, by simp [HasGraphPattern], ?_, Matrix.rank_zero⟩
    intro C hC
    rw [Matrix.rank_zero, card_eq_zero] at hC
    subst C
    exact linearIndependent_empty_type
  have hn : 0 ∉ feasibleRanks (⊤ : SimpleGraph V) K := by
    rintro ⟨A, hA, _, hzero⟩
    have he := A.rank_eq_finrank_span_cols
    rw [hzero] at he
    have hc := Submodule.finrank_eq_zero.mp he.symm
    have hm : A.col b ∈ Submodule.span K (Set.range A.col) :=
      Submodule.subset_span ⟨b, rfl⟩
    rw [hc, Submodule.mem_bot] at hm
    exact ((hA a b hab).mpr (show (⊤ : SimpleGraph V).Adj a b by simpa using hab)) (congrFun hm a)
  refine ⟨⟨V, inferInstance, K, inferInstance⟩, ⊥, ⊤, ?_⟩
  intro he
  change feasibleRanks (⊥ : SimpleGraph V) K = feasibleRanks (⊤ : SimpleGraph V) K at he
  rw [he] at hz
  exact hn hz

private theorem sensitivity (L : Realization signature.{u, w} → Prop) (h : ¬ L rejected) :
    Sensitivity ⟨signature.{u, w}, L⟩ actual :=
  ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, h⟩,
    fun e => nomatch e⟩

abbrev minimumArena : Arena where
  signature := signature.{u, w}
  Law R := ∀ {V : Type u} [fV : Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type w) [fK : Field K] [Infinite K],
    minimumRank G K = minimumRankFormula G ∧
      IsLeast (R.readout () ⟨V, fV, K, fK⟩ G) (minimumRankFormula G)

private theorem minimum_rejected : ¬ minimumArena.{u, w}.Law rejected := by
  classical
  intro h
  exact (h (⊥ : SimpleGraph (ULift.{u} Unit)) (ULift.{w} ℚ)).2.1

def minimumEvidence : Registration minimumArena.{u, w} (type_of% (@minimum_rank_eq.{u, w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimum_rank_eq.{u, w}, rejected, minimum_rejected⟩
  sensitivity := sensitivity minimumArena.Law minimum_rejected
  dependence := dependence

def minimumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@minimum_rank_eq.{u, w}) (Realization signature.{u, w}) Unit Unit where
  unitName := `D5.FullSpark.minimum_rank_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.FullSpark.MinimumRank.minimumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @feasibleRanks _ p.2.1 G _ p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.MinimumRank
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev isolatedArena : Arena where
  signature := signature.{u, w}
  Law R := ∀ {V : Type u} [fV : Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type w) [fK : Field K] [Infinite K],
    G ≠ ⊥ → (∃ v, G.degree v = 0) →
      R.readout () ⟨V, fV, K, fK⟩ G = {Fintype.card V}

private theorem isolated_rejected : ¬ isolatedArena.{u, w}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 3)
  let a : V := ⟨0⟩
  let b : V := ⟨1⟩
  let c : V := ⟨2⟩
  have hab : a ≠ b := by decide
  have hca : c ≠ a := by decide
  have hcb : c ≠ b := by decide
  let G : SimpleGraph V := {
    Adj := fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    symm := ⟨fun _ _ hxy => hxy.elim (fun h => Or.inr ⟨h.2, h.1⟩)
      (fun h => Or.inl ⟨h.2, h.1⟩)⟩
    loopless := ⟨fun _ hxx => hxx.elim (fun h => hab (h.1.symm.trans h.2))
      (fun h => hab (h.2.symm.trans h.1))⟩ }
  have hadj : G.Adj a b := Or.inl ⟨rfl, rfl⟩
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨a, b, hadj⟩
  have hdeg : G.degree c = 0 := by
    rw [G.degree_eq_zero_iff_notMem_support, G.mem_support]
    rintro ⟨_, hd | hd⟩
    · exact hca hd.1
    · exact hcb hd.1
  have he := h G (ULift.{w} ℚ) hG ⟨c, hdeg⟩
  have hm : Fintype.card V ∈ ({Fintype.card V} : Set ℕ) := Set.mem_singleton _
  change (∅ : Set ℕ) = {Fintype.card V} at he
  rw [← he] at hm
  exact hm

def isolatedEvidence : Registration isolatedArena.{u, w}
    (type_of% (@feasible_ranks_eq_singleton_of_isolated.{u, w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_ranks_eq_singleton_of_isolated.{u, w}, rejected, isolated_rejected⟩
  sensitivity := sensitivity isolatedArena.Law isolated_rejected
  dependence := dependence

def isolatedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_ranks_eq_singleton_of_isolated.{u, w}) (Realization signature.{u, w}) Unit Unit where
  unitName := `D5.FullSpark.feasible_ranks_eq_singleton_of_isolated.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.FullSpark.MinimumRank.isolatedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨isolatedArena⟩
  objectArena := .source ⟨isolatedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source isolatedArena ⟨isolatedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @feasibleRanks _ p.2.1 G _ p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.MinimumRank
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.FullSpark.MinimumRank
