/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An edge bound for crossings without an alternating five-vertex path. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.CrossingPath

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open scoped BigOperators Classical

variable {V : Type*}

/-- An alternating path with two distinct vertices in `A` and three distinct
vertices in `B`. Disjoint sides ensure that all five vertices are distinct. -/
def CrossingFive (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ (a : Fin 2 ↪ V) (b : Fin 3 ↪ V), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
    ∀ i : Fin 2, G.Adj (b i.castSucc) (a i) ∧ G.Adj (a i) (b i.succ)

private theorem crossingFive_of_minDegrees {G : SimpleGraph V} {A B : Finset V}
    (hB : B.Nonempty) (ha : ∀ x ∈ A, 3 ≤ count G x B) (hb : ∀ x ∈ B, 2 ≤ count G x A) :
    CrossingFive G A B := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨a₀, ha₀, _⟩ := pick_outside_list (s := neighborsIn G b₀ A) []
    ((by decide : 0 < 2).trans_le (hb b₀ hb₀))
  obtain ⟨ha₀A, hb₀a₀⟩ := mem_neighborsIn.mp ha₀
  obtain ⟨b₁, hb₁, hn₁⟩ := pick_outside_list (s := neighborsIn G a₀ B) [b₀]
    ((by decide : 1 < 3).trans_le (ha a₀ ha₀A))
  obtain ⟨hb₁B, ha₀b₁⟩ := mem_neighborsIn.mp hb₁
  obtain ⟨a₁, ha₁, hm₁⟩ := pick_outside_list (s := neighborsIn G b₁ A) [a₀]
    ((by decide : 1 < 2).trans_le (hb b₁ hb₁B))
  obtain ⟨ha₁A, hb₁a₁⟩ := mem_neighborsIn.mp ha₁
  obtain ⟨b₂, hb₂, hn₂⟩ := pick_outside_list (s := neighborsIn G a₁ B) [b₀, b₁]
    ((by decide : 2 < 3).trans_le (ha a₁ ha₁A))
  obtain ⟨hb₂B, ha₁b₂⟩ := mem_neighborsIn.mp hb₂
  simp at hm₁ hn₁ hn₂
  have hAinj : [a₀, a₁].Nodup := by simp [Ne.symm hm₁]
  have hBinj : [b₀, b₁, b₂].Nodup := by
    simp [List.nodup_cons, Ne.symm hn₁, Ne.symm hn₂.1, Ne.symm hn₂.2]
  refine ⟨⟨[a₀, a₁].get, List.nodup_iff_injective_get.mp hAinj⟩,
    ⟨[b₀, b₁, b₂].get, List.nodup_iff_injective_get.mp hBinj⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    exacts [⟨hb₀a₀, ha₀b₁⟩, ⟨hb₁a₁, ha₁b₂⟩]

/-- Deleting vertices of crossing degree at most two in `A` or one in `B`
bounds the crossing whenever there is no alternating path of the given form. -/
theorem crossingEdges_add_two_le_of_no_crossingFive {G : SimpleGraph V} {A B : Finset V}
    (hA : 1 ≤ A.card) (hB : 2 ≤ B.card) (h : ¬ CrossingFive G A B) :
    crossingEdges G A B + 2 ≤ 2 * A.card + B.card := by
  classical
  change (∑ x ∈ A, count G x B) + 2 ≤ _
  have hsum := sum_count_le G (s := A) (fun x _ => count_le_card G x B)
  by_cases hAeq : A.card = 1
  · rw [hAeq, one_mul] at hsum
    omega
  by_cases hBeq : B.card = 2
  · rw [hBeq] at hsum
    omega
  by_cases ha : ∀ x ∈ A, 3 ≤ count G x B
  · have hb : ¬ ∀ x ∈ B, 2 ≤ count G x A :=
      fun hb => h (crossingFive_of_minDegrees (card_pos.mp (by omega)) ha hb)
    push Not at hb
    obtain ⟨x, hx, hdeg⟩ := hb
    have hpath : ¬ CrossingFive G A (B.erase x) := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, ha', fun i => mem_of_mem_erase (hb' i), he⟩
    have hcard := card_erase_add_one hx
    have hrec := crossingEdges_add_two_le_of_no_crossingFive hA (by omega) hpath
    change (∑ y ∈ A, count G y (B.erase x)) + 2 ≤ _ at hrec
    rw [count_comm G A (B.erase x)] at hrec
    rw [count_comm G A B, ← sum_erase_add B (fun y => count G y A) hx]
    omega
  · push Not at ha
    obtain ⟨x, hx, hdeg⟩ := ha
    have hpath : ¬ CrossingFive G (A.erase x) B := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, fun i => mem_of_mem_erase (ha' i), hb', he⟩
    have hcard := card_erase_add_one hx
    have hrec := crossingEdges_add_two_le_of_no_crossingFive (by omega) hB hpath
    change (∑ y ∈ A.erase x, count G y B) + 2 ≤ _ at hrec
    rw [← sum_erase_add A (fun y => count G y B) hx]
    omega
termination_by A.card + B.card
decreasing_by all_goals omega

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
