import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
import Reg.Support.SingleDependentReadout

/-! The unused-edge count as an observation on the full fixed-support family. -/

namespace Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation

open _root_.D5.S3.Combinatorics.Hypergraphs.ZhangThresholdIndependenceRefutation (KHypergraph)
open _root_.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => KHypergraph 3 (Fin n)) (fun _ => ℕ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ U => (unusedEdges U).card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (U : KHypergraph 3 (Fin n)),
    IsGreatest {m : ℕ | ∃ H : Fin 2 → KHypergraph 3 (Fin n),
      (H 0).edges ∪ (H 1).edges = U.edges ∧ ¬ HasTwoColoredF5 H ∧
      (∑ i, (H i).edges.card) = m} (U.edges.card + R.readout () n U)

private def emptySupport (n : ℕ) : KHypergraph 3 (Fin n) :=
  ⟨∅, by simp⟩

private def singleTriple : KHypergraph 3 (Fin 3) :=
  ⟨{Finset.univ}, by decide⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨H, hU, _, hcount⟩ := (h (emptySupport 0)).1
  change (H 0).edges ∪ (H 1).edges = ∅ at hU
  obtain ⟨h0, h1⟩ := Finset.union_eq_empty.mp hU
  rw [Fin.sum_univ_two, h0, h1] at hcount
  exact (by decide : (0 : ℕ) + 0 ≠ 0 + 1) hcount

noncomputable def sourceRegistration : Registration arena (type_of% @fixedSupportMaximum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixedSupportMaximum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    have noEmbedding (f : Fin 5 ↪ Fin 3) : False := by
      have h := Fintype.card_le_of_injective f f.injective
      simp at h
    have singleUnused : unusedEdges singleTriple = singleTriple.edges := by
      classical
      ext e
      exact ⟨fun he => (Finset.mem_filter.mp he).1, fun he =>
        Finset.mem_filter.mpr ⟨he, fun ⟨f, _⟩ => noEmbedding f⟩⟩
    refine ⟨3, emptySupport 3, singleTriple, ?_⟩
    change (unusedEdges (emptySupport 3)).card ≠ (unusedEdges singleTriple).card
    rw [singleUnused]
    have emptyUnused : unusedEdges (emptySupport 3) = ∅ := by
      classical
      exact Finset.subset_empty.mp (Finset.filter_subset _ _)
    rw [emptyUnused]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixedSupportMaximum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation.fixedSupportMaximum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ U => (unusedEdges U).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
