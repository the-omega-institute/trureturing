/- GID: D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.claim; result=D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.result; claim=D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation.claim
   digest: Seven pentagons of GP(7,2) refute both nonvacuous readings of Hausmann Question 5.3. -/

import Lean.Elab.Tactic.Omega
import D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion54Refutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
Will Hausmann, arXiv:2611.05178v1, §5, Question 5.3.
https://arxiv.org/pdf/2611.05178v1#page=13

The input class is all finite triangle-free subcubic simple graphs. The
ordinary reading requires both parts to be nonempty. The second reading
allows empty parts and requires residual bipartiteness explicitly, as in the
structural premise for Theorem 2.2. With empty parts allowed, `L = ∅` and
`R = Set.univ` satisfy the local test alone.

`HausmannQuestion54Refutation.counterGraph` supplies the same labelled
GP(7,2), with its decidable adjacency. Its `legal` theorem gives the degree
bound and odd girth five. A triangle would give a simple odd cycle of length
three, so this graph lies in the input class.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion53Refutation

open D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion54Refutation
  (counterGraph legal)
open scoped BigOperators

/-- Either scoped conclusion may be chosen separately for each input graph.
The nonempty-parts assertion and the residual-bipartite assertion each imply
this claim by taking the corresponding branch of its disjunction. -/
def claim : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  (∀ v, G.degree v ≤ 3) →
  (¬ ∃ s : Finset V, G.IsNClique 3 s) →
  ∃ L R : Set V, Disjoint L R ∧ L ∪ R = Set.univ ∧ G.IsIndepSet L ∧
    ((L.Nonempty ∧ R.Nonempty) ∨ (G.induce R).Colorable 2) ∧
    ∀ (C : (G.induce R).ConnectedComponent) (v : V), v ∈ L →
      (G.induce (Subtype.val '' C.supp ∪ {v})).Colorable 2

private def outer (i : Fin 7) : Fin 14 := ⟨i.val, by omega⟩

private def inner (i : Fin 7) : Fin 14 := ⟨7 + i.val, by omega⟩

/-- The five positions follow the cycle in order, with indices modulo seven
in the layers and modulo five along the pentagon. -/
private def pentagon (i : Fin 7) : Fin 5 → Fin 14 :=
  ![outer i, outer (i + 1), outer (i + 2), inner (i + 2), inner i]

private theorem pentagon_positions_eq :
    ∀ (i : Fin 7) (j k : Fin 5), pentagon i j = pentagon i k → j = k := by
  decide +kernel

private theorem pentagon_adj :
    ∀ (i : Fin 7) (j : Fin 5), counterGraph.Adj (pentagon i j) (pentagon i (j + 1)) := by
  decide +kernel

private theorem outer_adj :
    ∀ i : Fin 7, counterGraph.Adj (outer i) (outer (i + 1)) := by
  decide +kernel

private theorem inner_adj :
    ∀ i : Fin 7, counterGraph.Adj (inner i) (inner (i + 2)) := by
  decide +kernel

private theorem sum_shift {n : ℕ} [NeZero n] (f : Fin n → ℕ) (k : Fin n) :
    (∑ i : Fin n, f (i + k)) = ∑ i : Fin n, f i := by
  let shift : Fin n ≃ Fin n :=
    { toFun := fun i => i + k
      invFun := fun i => i - k
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  exact shift.sum_comp f

/-- Summing the constraints on consecutive positions counts each weight twice. -/
private theorem doubled_sum_le {n : ℕ} [NeZero n] (f : Fin n → ℕ) (k : Fin n)
    (h : ∀ i, f i + f (i + k) ≤ 1) : 2 * (∑ i : Fin n, f i) ≤ n := by
  have bound : (∑ i : Fin n, (f i + f (i + k))) ≤ n := calc
    _ ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => h i
    _ = n := by simp
  rw [Finset.sum_add_distrib, sum_shift f k] at bound
  omega

/-- Each outer vertex contributes in three rows and each inner vertex in two. -/
private theorem pentagon_incidence (weight : Fin 14 → ℕ) :
    (∑ i : Fin 7, ∑ j : Fin 5, weight (pentagon i j)) =
      3 * (∑ i : Fin 7, weight (outer i)) + 2 * (∑ i : Fin 7, weight (inner i)) := by
  have row (i : Fin 7) : (∑ j : Fin 5, weight (pentagon i j)) =
      weight (outer i) + (weight (outer (i + 1)) + (weight (outer (i + 2)) +
        (weight (inner (i + 2)) + weight (inner i)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero, pentagon,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp_rw [row, Finset.sum_add_distrib]
  rw [sum_shift (fun i => weight (outer i)) 1, sum_shift (fun i => weight (outer i)) 2,
    sum_shift (fun i => weight (inner i)) 2]
  omega

private theorem finTwo_add_of_ne :
    ∀ a b : Fin 2, a ≠ b → a.val + b.val = 1 := by
  decide +kernel

/-- Alternating colors across the five edges would make twice the sum of
the numeric colors equal to five. -/
private theorem pentagon_not_colorable (i : Fin 7) {S : Set (Fin 14)}
    (hS : ∀ j, pentagon i j ∈ S) : ¬ (counterGraph.induce S).Colorable 2 := by
  rintro ⟨coloring⟩
  let vertex (j : Fin 5) : S := ⟨pentagon i j, hS j⟩
  let color (j : Fin 5) : ℕ := (coloring (vertex j)).val
  have pair (j : Fin 5) : color j + color (j + 1) = 1 := by
    have edge : (counterGraph.induce S).Adj (vertex j) (vertex (j + 1)) :=
      SimpleGraph.induce_adj.mpr (pentagon_adj i j)
    exact finTwo_add_of_ne _ _ (coloring.valid edge)
  have count : (∑ j : Fin 5, (color j + color (j + 1))) = 5 := calc
    _ = ∑ _j : Fin 5, (1 : ℕ) := Finset.sum_congr rfl fun j _ => pair j
    _ = 5 := by simp
  rw [Finset.sum_add_distrib, sum_shift color 1] at count
  omega

/-- Rotate the omitted position to zero. Positions one through four lie in
a single residual component along their three consecutive edges. Position
zero is either adjacent to position one inside the residual graph or is
the vertex adjoined to the component. -/
private theorem pentagon_in_component_union (i : Fin 7) (k : Fin 5) (v : Fin 14)
    {R : Set (Fin 14)} (hTail : ∀ j : Fin 5, j ≠ k → pentagon i j ∈ R)
    (hPivot : pentagon i k ∈ R ∨ pentagon i k = v) :
    ∃ C : (counterGraph.induce R).ConnectedComponent,
      ∀ j, pentagon i j ∈ Subtype.val '' C.supp ∪ {v} := by
  let p (j : Fin 5) : Fin 14 := pentagon i (j + k)
  have adj (j : Fin 5) : counterGraph.Adj (p j) (p (j + 1)) := by
    change counterGraph.Adj (pentagon i (j + k)) (pentagon i ((j + 1) + k))
    rw [add_right_comm j 1 k]
    exact pentagon_adj i (j + k)
  have tail {j : Fin 5} (hj : j ≠ 0) : p j ∈ R :=
    hTail (j + k) (fun h => hj (add_right_cancel (h.trans (zero_add k).symm)))
  let x1 : R := ⟨p 1, tail (by decide +kernel)⟩
  let x2 : R := ⟨p 2, tail (by decide +kernel)⟩
  let x3 : R := ⟨p 3, tail (by decide +kernel)⟩
  let x4 : R := ⟨p 4, tail (by decide +kernel)⟩
  let C := (counterGraph.induce R).connectedComponentMk x1
  have step {x y : R} (hx : x ∈ C.supp) (hxy : counterGraph.Adj x.val y.val) :
      y ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hxy).mp hx
  have m1 : x1 ∈ C.supp := rfl
  have m2 : x2 ∈ C.supp := step m1 (adj 1)
  have m3 : x3 ∈ C.supp := step m2 (adj 2)
  have m4 : x4 ∈ C.supp := step m3 (adj 3)
  have m0 : p 0 ∈ Subtype.val '' C.supp ∪ {v} := by
    rcases hPivot with h0 | h0
    · let x0 : R := ⟨p 0, by simpa only [p, zero_add] using h0⟩
      exact Or.inl ⟨x0, step (y := x0) m1 (adj 0).symm, rfl⟩
    · exact Or.inr (Set.mem_singleton_iff.mpr (by simpa only [p, zero_add] using h0))
  have rotated (j : Fin 5) : p j ∈ Subtype.val '' C.supp ∪ {v} := by
    fin_cases j
    · exact m0
    · exact Or.inl ⟨x1, m1, rfl⟩
    · exact Or.inl ⟨x2, m2, rfl⟩
    · exact Or.inl ⟨x3, m3, rfl⟩
    · exact Or.inl ⟨x4, m4, rfl⟩
  refine ⟨C, fun j => ?_⟩
  simpa only [p, sub_add_cancel] using rotated (j - k)

private theorem pentagon_has_two (i : Fin 7) {L R : Set (Fin 14)}
    (hCover : L ∪ R = Set.univ) (hScope : L.Nonempty ∨ (counterGraph.induce R).Colorable 2)
    (hLocal : ∀ (C : (counterGraph.induce R).ConnectedComponent) (v : Fin 14), v ∈ L →
      (counterGraph.induce (Subtype.val '' C.supp ∪ {v})).Colorable 2) :
    ∃ j k : Fin 5, pentagon i j ≠ pentagon i k ∧ pentagon i j ∈ L ∧ pentagon i k ∈ L := by
  classical
  have outside_mem_R {v : Fin 14} (hv : v ∉ L) : v ∈ R := by
    have covered : v ∈ L ∪ R := by simpa only [hCover] using Set.mem_univ v
    exact covered.resolve_left hv
  by_contra hTwo
  by_cases hHit : ∃ k : Fin 5, pentagon i k ∈ L
  · obtain ⟨k, hk⟩ := hHit
    have hTail (j : Fin 5) (hjk : j ≠ k) : pentagon i j ∈ R :=
      outside_mem_R (fun hj =>
        hTwo ⟨j, k, fun heq => hjk (pentagon_positions_eq i j k heq), hj, hk⟩)
    obtain ⟨C, hMembers⟩ := pentagon_in_component_union i k (pentagon i k) hTail (Or.inr rfl)
    exact pentagon_not_colorable i hMembers (hLocal C (pentagon i k) hk)
  · have allR (j : Fin 5) : pentagon i j ∈ R :=
      outside_mem_R (fun hj => hHit ⟨j, hj⟩)
    rcases hScope with ⟨v, hv⟩ | hResidual
    · obtain ⟨C, hMembers⟩ := pentagon_in_component_union i 0 v
        (fun j _ => allR j) (Or.inl (allR 0))
      exact pentagon_not_colorable i hMembers (hLocal C v hv)
    · exact pentagon_not_colorable i allR hResidual

open scoped Classical in
private noncomputable def selected (L : Set (Fin 14)) (v : Fin 14) : ℕ :=
  if v ∈ L then 1 else 0

private theorem selected_adj_le {L : Set (Fin 14)} (hL : counterGraph.IsIndepSet L)
    {a b : Fin 14} (hab : counterGraph.Adj a b) : selected L a + selected L b ≤ 1 := by
  classical
  by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
  · exact (hL ha hb hab.ne hab).elim
  all_goals simp [selected, ha, hb]

private theorem pentagon_count (i : Fin 7) {L : Set (Fin 14)}
    (hL : counterGraph.IsIndepSet L)
    (hTwo : ∃ j k : Fin 5,
      pentagon i j ≠ pentagon i k ∧ pentagon i j ∈ L ∧ pentagon i k ∈ L) :
    (∑ j : Fin 5, selected L (pentagon i j)) = 2 := by
  classical
  have upper := doubled_sum_le (fun j : Fin 5 => selected L (pentagon i j)) 1
    (fun j => selected_adj_le hL (pentagon_adj i j))
  obtain ⟨j, k, hDistinct, hj, hk⟩ := hTwo
  have hjk : j ≠ k := fun heq => hDistinct (congrArg (pentagon i) heq)
  have lower : 2 ≤ ∑ t : Fin 5, selected L (pentagon i t) := calc
    2 = ∑ t ∈ ({j, k} : Finset (Fin 5)), selected L (pentagon i t) := by
      simp [Finset.sum_pair hjk, selected, hj, hk]
    _ ≤ ∑ t : Fin 5, selected L (pentagon i t) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- A nonempty independent side or a 2-colorable residual graph suffices
to activate the pentagon obstruction. -/
private theorem partition_impossible {L R : Set (Fin 14)}
    (hCover : L ∪ R = Set.univ) (hL : counterGraph.IsIndepSet L)
    (hScope : L.Nonempty ∨ (counterGraph.induce R).Colorable 2)
    (hLocal : ∀ (C : (counterGraph.induce R).ConnectedComponent) (v : Fin 14), v ∈ L →
      (counterGraph.induce (Subtype.val '' C.supp ∪ {v})).Colorable 2) : False := by
  have rows : (∑ i : Fin 7, ∑ j : Fin 5, selected L (pentagon i j)) = 14 := calc
    _ = ∑ _i : Fin 7, (2 : ℕ) :=
      Finset.sum_congr rfl fun i _ => pentagon_count i hL (pentagon_has_two i hCover hScope hLocal)
    _ = 14 := by decide +kernel
  rw [pentagon_incidence (selected L)] at rows
  have outerBound := doubled_sum_le (fun i => selected L (outer i)) 1
    (fun i => selected_adj_le hL (outer_adj i))
  have innerBound := doubled_sum_le (fun i => selected L (inner i)) 2
    (fun i => selected_adj_le hL (inner_adj i))
  let a := ∑ i : Fin 7, selected L (outer i)
  let b := ∑ i : Fin 7, selected L (inner i)
  change 3 * a + 2 * b = 14 at rows
  change 2 * a ≤ 7 at outerBound
  change 2 * b ≤ 7 at innerBound
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have haEven : a % 2 = 0 := by omega
  -- The even outer count is at most two, giving at most twelve incidences.
  omega

private theorem triangle_free : ¬ ∃ s : Finset (Fin 14), counterGraph.IsNClique 3 s := by
  intro h
  obtain ⟨v, w, hCycle, hLength⟩ := counterGraph.is3Clique_iff_exists_cycle_length_three.mp h
  have hOdd : Odd w.length := by
    rw [hLength]
    exact ⟨1, rfl⟩
  have hMin : 5 ≤ w.length := legal.2.2 v w hCycle hOdd
  omega

/-- GP(7,2) refutes the common assertion and hence both scoped readings. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨L, R, _, hCover, hL, hScope, hLocal⟩ :=
    h (Fin 14) counterGraph legal.1 triangle_free
  exact partition_impossible hCover hL (hScope.imp And.left id) hLocal

end D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion53Refutation
