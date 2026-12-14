/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deletion bound for crossings without an alternating seven-vertex path. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-! An alternating path can be chosen greedily in a crossing when both sides
have sufficient minimum degree. Deleting low-degree vertices gives an edge bound. -/

public section

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*}

open Classical in
private noncomputable def neighborsIn (G : SimpleGraph V) (x : V) (s : Finset V) :
    Finset V := s.filter (G.Adj x)

@[simp] private theorem mem_neighborsIn {G : SimpleGraph V} {x y : V} {s : Finset V} :
    y ∈ neighborsIn G x s ↔ y ∈ s ∧ G.Adj x y := by
  classical
  exact Finset.mem_filter

private noncomputable def count (G : SimpleGraph V) (x : V) (s : Finset V) : ℕ :=
  (neighborsIn G x s).card

private theorem count_le_card (G : SimpleGraph V) (x : V) (s : Finset V) :
    count G x s ≤ s.card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem count_comm (G : SimpleGraph V) (s t : Finset V) :
    (∑ x ∈ s, count G x t) = ∑ y ∈ t, count G y s := by
  classical
  simp only [count, neighborsIn, Finset.card_filter]
  rw [Finset.sum_comm]
  congr 1
  funext y
  congr 1
  funext x
  rw [G.adj_comm (u := x) (v := y)]

private theorem pick_outside {s t : Finset V} (h : t.card < s.card) :
    ∃ x ∈ s, x ∉ t := by
  by_contra! hn
  exact h.not_ge (Finset.card_le_card hn)

open Classical in
private theorem card_le_of_list_mem (xs : List V) : xs.toFinset.card ≤ xs.length :=
  List.toFinset_card_le xs

open Classical in
private theorem pick_outside_list {s : Finset V} (xs : List V) (h : xs.length < s.card) :
    ∃ x ∈ s, x ∉ xs := by
  simpa using pick_outside (lt_of_le_of_lt (card_le_of_list_mem xs) h)

/-- An alternating seven-vertex path with four distinct vertices indexed in
the second side and three in the first. On disjoint sides all seven are distinct. -/
@[expose] def CrossingPath (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ (a : Fin 3 ↪ V) (b : Fin 4 ↪ V), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
    ∀ i : Fin 3, G.Adj (b i.castSucc) (a i) ∧ G.Adj (a i) (b i.succ)

private theorem crossingPath_of_minDegrees {G : SimpleGraph V} {A B : Finset V}
    (hB : B.Nonempty) (ha : ∀ x ∈ A, 4 ≤ count G x B)
    (hb : ∀ x ∈ B, 3 ≤ count G x A) : CrossingPath G A B := by
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨a₀, ha₀, _⟩ := pick_outside_list (s := neighborsIn G b₀ A) []
    (by change 0 < count G b₀ A; exact Nat.lt_of_lt_of_le (by decide) (hb b₀ hb₀))
  obtain ⟨ha₀A, hb₀a₀⟩ := mem_neighborsIn.mp ha₀
  obtain ⟨b₁, hb₁, hn₁⟩ := pick_outside_list (s := neighborsIn G a₀ B) [b₀]
    (by change 1 < count G a₀ B; have := ha a₀ ha₀A; omega)
  obtain ⟨hb₁B, ha₀b₁⟩ := mem_neighborsIn.mp hb₁
  obtain ⟨a₁, ha₁, hm₁⟩ := pick_outside_list (s := neighborsIn G b₁ A) [a₀]
    (by change 1 < count G b₁ A; have := hb b₁ hb₁B; omega)
  obtain ⟨ha₁A, hb₁a₁⟩ := mem_neighborsIn.mp ha₁
  obtain ⟨b₂, hb₂, hn₂⟩ := pick_outside_list (s := neighborsIn G a₁ B) [b₀, b₁]
    (by change 2 < count G a₁ B; have := ha a₁ ha₁A; omega)
  obtain ⟨hb₂B, ha₁b₂⟩ := mem_neighborsIn.mp hb₂
  obtain ⟨a₂, ha₂, hm₂⟩ := pick_outside_list (s := neighborsIn G b₂ A) [a₀, a₁]
    (by change 2 < count G b₂ A; have := hb b₂ hb₂B; omega)
  obtain ⟨ha₂A, hb₂a₂⟩ := mem_neighborsIn.mp ha₂
  obtain ⟨b₃, hb₃, hn₃⟩ := pick_outside_list (s := neighborsIn G a₂ B) [b₀, b₁, b₂]
    (by change 3 < count G a₂ B; have := ha a₂ ha₂A; omega)
  obtain ⟨hb₃B, ha₂b₃⟩ := mem_neighborsIn.mp hb₃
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
@[expose] noncomputable def crossingEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (G.Adj x)).card

/-- If neither side is below the corresponding stopping size, an alternating
path exclusion bounds the crossing by the degree cost of deleting down to
two vertices on the first side or three on the second. -/
theorem crossingEdges_add_six_le_of_no_path {G : SimpleGraph V} {A B : Finset V}
    (hA : 2 ≤ A.card) (hB : 3 ≤ B.card) (h : ¬ CrossingPath G A B) :
    crossingEdges G A B + 6 ≤ 3 * A.card + 2 * B.card := by
  classical
  change (∑ x ∈ A, count G x B) + 6 ≤ _
  by_cases hAeq : A.card = 2
  · have hsum : (∑ x ∈ A, count G x B) ≤ A.card * B.card := by
      simpa using (Finset.sum_le_sum (fun x (_ : x ∈ A) => count_le_card G x B))
    rw [hAeq] at hsum ⊢
    omega
  by_cases hBeq : B.card = 3
  · have hsum : (∑ x ∈ A, count G x B) ≤ A.card * B.card := by
      simpa using (Finset.sum_le_sum (fun x (_ : x ∈ A) => count_le_card G x B))
    rw [hBeq] at hsum ⊢
    omega
  by_cases ha : ∀ x ∈ A, 4 ≤ count G x B
  · have hb : ¬ ∀ x ∈ B, 3 ≤ count G x A := by
      intro hb
      exact h (crossingPath_of_minDegrees (Finset.card_pos.mp (by omega)) ha hb)
    push Not at hb
    obtain ⟨x, hx, hdeg⟩ := hb
    have hpath : ¬ CrossingPath G A (B.erase x) := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, ha', fun i => Finset.mem_of_mem_erase (hb' i), he⟩
    have hcard := Finset.card_erase_add_one hx
    have hrec := crossingEdges_add_six_le_of_no_path hA (by omega) hpath
    change (∑ y ∈ A, count G y (B.erase x)) + 6 ≤ _ at hrec
    rw [count_comm G A (B.erase x)] at hrec
    rw [count_comm G A B, ← Finset.sum_erase_add B (fun y => count G y A) hx]
    omega
  · push Not at ha
    obtain ⟨x, hx, hdeg⟩ := ha
    have hpath : ¬ CrossingPath G (A.erase x) B := by
      rintro ⟨a, b, ha', hb', he⟩
      exact h ⟨a, b, fun i => Finset.mem_of_mem_erase (ha' i), hb', he⟩
    have hcard := Finset.card_erase_add_one hx
    have hrec := crossingEdges_add_six_le_of_no_path (by omega) hB hpath
    change (∑ y ∈ A.erase x, count G y B) + 6 ≤ _ at hrec
    rw [← Finset.sum_erase_add A (fun y => count G y B) hx]
    omega
termination_by A.card + B.card
decreasing_by
  all_goals simp_wf
  all_goals omega

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
