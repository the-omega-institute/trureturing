/- GID: D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact total for two layers at fixed support counts every support edge once and every edge unused by F5 twice. -/

import D5.S3.Combinatorics.Hypergraphs.ZhangThresholdIndependenceRefutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

/-!
Wang, Wang, and Yang, EJC 33(4), #P4.18, Section 5, Conjecture 23
(arXiv:2507.04579v2, Conjecture 5.2), DOI 10.37236/14444.
-/

namespace D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation

open ZhangThresholdIndependenceRefutation (KHypergraph)
open scoped BigOperators

/-- The three edges of F5 select copies from exactly two of the color layers. -/
def HasTwoColoredF5 {n p : ℕ} (H : Fin p → KHypergraph 3 (Fin n)) : Prop :=
  ∃ (f : Fin 5 ↪ Fin n) (i j k : Fin p),
    ({i, j, k} : Finset (Fin p)).card = 2 ∧
    ({0, 1, 2} : Finset (Fin 5)).map f ∈ (H i).edges ∧
    ({0, 1, 3} : Finset (Fin 5)).map f ∈ (H j).edges ∧
    ({2, 3, 4} : Finset (Fin 5)).map f ∈ (H k).edges

private def IsF5Embedding {n : ℕ} (U : KHypergraph 3 (Fin n)) (f : Fin 5 ↪ Fin n) : Prop :=
  ({0, 1, 2} : Finset (Fin 5)).map f ∈ U.edges ∧
  ({0, 1, 3} : Finset (Fin 5)).map f ∈ U.edges ∧
  ({2, 3, 4} : Finset (Fin 5)).map f ∈ U.edges

/-- The support edges that occur in no injective copy of F5 in the support. -/
noncomputable def unusedEdges {n : ℕ} (U : KHypergraph 3 (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact U.edges.filter fun e =>
    ¬ ∃ f : Fin 5 ↪ Fin n, IsF5Embedding U f ∧
      (e = ({0, 1, 2} : Finset (Fin 5)).map f ∨ e = ({0, 1, 3} : Finset (Fin 5)).map f ∨
        e = ({2, 3, 4} : Finset (Fin 5)).map f)

private theorem chooseTwoColors (i j : Fin 2) :
    ∃ c : Fin 2, ({c, i, j} : Finset (Fin 2)).card = 2 := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private theorem overlap_subset_unusedEdges {n : ℕ} {U : KHypergraph 3 (Fin n)}
    {H : Fin 2 → KHypergraph 3 (Fin n)} (hU : (H 0).edges ∪ (H 1).edges = U.edges)
    (hfree : ¬ HasTwoColoredF5 H) : (H 0).edges ∩ (H 1).edges ⊆ unusedEdges U := by
  classical
  intro e he
  obtain ⟨h₀, h₁⟩ := Finset.mem_inter.mp he
  have available (a : Finset (Fin n)) (ha : a ∈ U.edges) : ∃ i : Fin 2, a ∈ (H i).edges := by
    rw [← hU, Finset.mem_union] at ha
    exact ha.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  have doubled (c : Fin 2) : e ∈ (H c).edges := by
    fin_cases c
    · exact h₀
    · exact h₁
  refine Finset.mem_filter.mpr ⟨hU ▸ Finset.mem_union_left _ h₀, ?_⟩
  rintro ⟨f, ⟨ha, hb, hc⟩, h | h | h⟩
  · obtain ⟨j, hj⟩ := available _ hb
    obtain ⟨k, hk⟩ := available _ hc
    obtain ⟨i, hi⟩ := chooseTwoColors j k
    exact hfree ⟨f, i, j, k, hi, h ▸ doubled i, hj, hk⟩
  · obtain ⟨i, hi⟩ := available _ ha
    obtain ⟨k, hk⟩ := available _ hc
    obtain ⟨j, hj⟩ := chooseTwoColors i k
    exact hfree ⟨f, i, j, k, by simpa only [Finset.insert_comm] using hj, hi, h ▸ doubled j, hk⟩
  · obtain ⟨i, hi⟩ := available _ ha
    obtain ⟨j, hj⟩ := available _ hb
    obtain ⟨k, hk⟩ := chooseTwoColors i j
    rw [Finset.insert_comm k i, Finset.pair_comm k j] at hk
    exact hfree ⟨f, i, j, k, hk, hi, hj, h ▸ doubled k⟩

/-- For a fixed union of two layers, the maximum F5-free total counts each support edge once
and each edge unused by F5 a second time. -/
theorem fixedSupportMaximum {n : ℕ} (U : KHypergraph 3 (Fin n)) :
    IsGreatest {m : ℕ | ∃ H : Fin 2 → KHypergraph 3 (Fin n),
      (H 0).edges ∪ (H 1).edges = U.edges ∧ ¬ HasTwoColoredF5 H ∧
      (∑ i, (H i).edges.card) = m} (U.edges.card + (unusedEdges U).card) := by
  classical
  have hsub : unusedEdges U ⊆ U.edges := Finset.filter_subset _ _
  constructor
  · let H : Fin 2 → KHypergraph 3 (Fin n) := Fin.cases U fun _ =>
      { edges := unusedEdges U, uniform := fun _ he => U.uniform _ (hsub he) }
    refine ⟨H, Finset.union_eq_left.mpr hsub, ?_, ?_⟩
    · rintro ⟨f, i, j, k, hcolors, hi, hj, hk⟩
      have inSupport (c : Fin 2) : (H c).edges ⊆ U.edges := by
        fin_cases c
        · exact Finset.Subset.rfl
        · exact hsub
      have hf : IsF5Embedding U f := ⟨inSupport i hi, inSupport j hj, inSupport k hk⟩
      have unused (e : Finset (Fin n)) (he : e ∈ unusedEdges U) := (Finset.mem_filter.mp he).2
      fin_cases i
      · fin_cases j
        · fin_cases k
          · exact (by decide : ¬ ({0, 0, 0} : Finset (Fin 2)).card = 2) hcolors
          · exact unused _ hk ⟨f, hf, Or.inr (Or.inr rfl)⟩
        · exact unused _ hj ⟨f, hf, Or.inr (Or.inl rfl)⟩
      · exact unused _ hi ⟨f, hf, Or.inl rfl⟩
    · rw [Fin.sum_univ_two]
      rfl
  · rintro m ⟨H, hU, hfree, rfl⟩
    rw [Fin.sum_univ_two, ← Finset.card_union_add_card_inter, hU]
    exact Nat.add_le_add_left (Finset.card_le_card (overlap_subset_unusedEdges hU hfree)) _

end D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
