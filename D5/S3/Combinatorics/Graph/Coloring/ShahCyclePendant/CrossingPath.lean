/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deletion bound for crossings without an alternating seven-vertex path. -/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import D5.S3.Combinatorics.Graph.DirectSquareWeakFour.LowDegreeCount

/-! An alternating path can be chosen greedily in a crossing when both sides
have sufficient minimum degree. Deleting low-degree vertices gives an edge bound. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open D5.S3.Combinatorics.Graph.DirectSquareWeakFour (neighborsIn sum_neighborsIn)
open scoped BigOperators Classical

variable {V : Type*}

/-- An alternating seven-vertex path with four distinct vertices indexed in
the second side and three in the first. On disjoint sides all seven are distinct. -/
def CrossingPath (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ (a : Fin 3 ↪ V) (b : Fin 4 ↪ V), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
    ∀ i : Fin 3, G.Adj (b i.castSucc) (a i) ∧ G.Adj (a i) (b i.succ)

private theorem crossingPath_of_minDegrees {G : SimpleGraph V} {A B : Finset V}
    (hB : B.Nonempty) (ha : ∀ x ∈ A, 4 ≤ (neighborsIn G B x).card)
    (hb : ∀ x ∈ B, 3 ≤ (neighborsIn G A x).card) : CrossingPath G A B := by
  have pick {s : Finset V} (xs : List V) (h : xs.length < s.card) :
      ∃ x ∈ s, x ∉ xs := by
    simpa only [List.mem_toFinset] using
      Finset.exists_mem_notMem_of_card_lt_card (xs.toFinset_card_le.trans_lt h)
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨a₀, ha₀, _⟩ := pick (s := neighborsIn G A b₀) [] ((by decide : 0 < 3).trans_le (hb b₀ hb₀))
  obtain ⟨ha₀A, hb₀a₀⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨b₁, hb₁, hn₁⟩ := pick (s := neighborsIn G B a₀) [b₀]
    ((by decide : 1 < 4).trans_le (ha a₀ ha₀A))
  obtain ⟨hb₁B, ha₀b₁⟩ := Finset.mem_filter.mp hb₁
  obtain ⟨a₁, ha₁, hm₁⟩ := pick (s := neighborsIn G A b₁) [a₀]
    ((by decide : 1 < 3).trans_le (hb b₁ hb₁B))
  obtain ⟨ha₁A, hb₁a₁⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨b₂, hb₂, hn₂⟩ := pick (s := neighborsIn G B a₁) [b₀, b₁]
    ((by decide : 2 < 4).trans_le (ha a₁ ha₁A))
  obtain ⟨hb₂B, ha₁b₂⟩ := Finset.mem_filter.mp hb₂
  obtain ⟨a₂, ha₂, hm₂⟩ := pick (s := neighborsIn G A b₂) [a₀, a₁]
    ((by decide : 2 < 3).trans_le (hb b₂ hb₂B))
  obtain ⟨ha₂A, hb₂a₂⟩ := Finset.mem_filter.mp ha₂
  obtain ⟨b₃, hb₃, hn₃⟩ := pick (s := neighborsIn G B a₂) [b₀, b₁, b₂]
    ((by decide : 3 < 4).trans_le (ha a₂ ha₂A))
  obtain ⟨hb₃B, ha₂b₃⟩ := Finset.mem_filter.mp hb₃
  have hAinj : [a₀, a₁, a₂].Nodup := by
    simp at hm₁ hm₂
    simp [List.nodup_cons, Ne.symm hm₁, Ne.symm hm₂.1, Ne.symm hm₂.2]
  have hBinj : [b₀, b₁, b₂, b₃].Nodup := by
    simp at hn₁ hn₂ hn₃
    simp [List.nodup_cons, Ne.symm hn₁, Ne.symm hn₂.1, Ne.symm hn₂.2,
      Ne.symm hn₃.1, Ne.symm hn₃.2.1, Ne.symm hn₃.2.2]
  let a : Fin 3 ↪ V := ⟨[a₀, a₁, a₂].get, List.nodup_iff_injective_get.mp hAinj⟩
  let b : Fin 4 ↪ V := ⟨[b₀, b₁, b₂, b₃].get, List.nodup_iff_injective_get.mp hBinj⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [ha₀A, ha₁A, ha₂A]
  · intro i
    fin_cases i
    exacts [hb₀, hb₁B, hb₂B, hb₃B]
  · intro i
    fin_cases i
    exacts [⟨hb₀a₀, ha₀b₁⟩, ⟨hb₁a₁, ha₁b₂⟩, ⟨hb₂a₂, ha₂b₃⟩]

open Classical in
/-- The number of adjacent pairs from the first side to the second. -/
noncomputable def crossingEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (G.Adj x)).card

/-- Every pair across disjoint sides is counted by the graph or by its complement. -/
theorem crossingEdges_add_compl_eq {G : SimpleGraph V} {A B : Finset V}
    (hdis : Disjoint A B) : crossingEdges G A B + crossingEdges Gᶜ B A = A.card * B.card := by
  classical
  have hrev : crossingEdges Gᶜ B A = crossingEdges Gᶜ A B := by
    simpa [crossingEdges, neighborsIn] using sum_neighborsIn Gᶜ B A (fun _ => 1)
  rw [hrev]
  unfold crossingEdges
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, B.card := by
      apply sum_congr rfl
      intro x hx
      have hfilter :
          @Finset.filter V (Gᶜ.Adj x) (fun _ => Classical.propDecidable _) B =
            B.filter (fun y => ¬G.Adj x y) := by
        ext y
        by_cases hy : y ∈ B
        · have hxy : x ≠ y := fun he => disjoint_left.mp hdis hx (he.symm ▸ hy)
          simp [hy, compl_adj, hxy]
        · simp [hy]
      rw [hfilter, card_filter_add_card_filter_not]
    _ = _ := by simp

/-- If neither side is below the corresponding stopping size, an alternating
path exclusion bounds the crossing by the degree cost of deleting down to
two vertices on the first side or three on the second. -/
theorem crossingEdges_add_six_le_of_no_path {G : SimpleGraph V} {A B : Finset V}
    (hA : 2 ≤ A.card) (hB : 3 ≤ B.card) (h : ¬ CrossingPath G A B) :
    crossingEdges G A B + 6 ≤ 3 * A.card + 2 * B.card := by
  classical
  change (∑ x ∈ A, (neighborsIn G B x).card) + 6 ≤ _
  have count_le_card (x : V) : (neighborsIn G B x).card ≤ B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases hAeq : A.card = 2
  · have hsum : (∑ x ∈ A, (neighborsIn G B x).card) ≤ A.card * B.card := by
      simpa using (Finset.sum_le_sum (fun x (_ : x ∈ A) => count_le_card x))
    rw [hAeq] at hsum ⊢
    omega
  by_cases hBeq : B.card = 3
  · have hsum : (∑ x ∈ A, (neighborsIn G B x).card) ≤ A.card * B.card := by
      simpa using (Finset.sum_le_sum (fun x (_ : x ∈ A) => count_le_card x))
    rw [hBeq] at hsum ⊢
    omega
  by_cases ha : ∀ x ∈ A, 4 ≤ (neighborsIn G B x).card
  · have hb : ¬ ∀ x ∈ B, 3 ≤ (neighborsIn G A x).card := by
      intro hb
      exact h (crossingPath_of_minDegrees (Finset.card_pos.mp (by omega)) ha hb)
    push Not at hb
    obtain ⟨x, hx, hdeg⟩ := hb
    have hpath : ¬ CrossingPath G A (B.erase x) := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, ha', fun i => Finset.mem_of_mem_erase (hb' i), he⟩
    have hcard := Finset.card_erase_add_one hx
    have hrec := crossingEdges_add_six_le_of_no_path hA (by omega) hpath
    have count_comm (T : Finset V) :
        (∑ y ∈ A, (neighborsIn G T y).card) = ∑ y ∈ T, (neighborsIn G A y).card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using sum_neighborsIn G A T (fun _ => 1)
    change (∑ y ∈ A, (neighborsIn G (B.erase x) y).card) + 6 ≤ _ at hrec
    rw [count_comm (B.erase x)] at hrec
    rw [count_comm B, ← Finset.sum_erase_add B (fun y => (neighborsIn G A y).card) hx]
    omega
  · push Not at ha
    obtain ⟨x, hx, hdeg⟩ := ha
    have hpath : ¬ CrossingPath G (A.erase x) B := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, fun i => Finset.mem_of_mem_erase (ha' i), hb', he⟩
    have hcard := Finset.card_erase_add_one hx
    have hrec := crossingEdges_add_six_le_of_no_path (by omega) hB hpath
    change (∑ y ∈ A.erase x, (neighborsIn G B y).card) + 6 ≤ _ at hrec
    rw [← Finset.sum_erase_add A (fun y => (neighborsIn G B y).card) hx]
    omega
termination_by A.card + B.card
decreasing_by
  all_goals simp_wf
  all_goals omega

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
