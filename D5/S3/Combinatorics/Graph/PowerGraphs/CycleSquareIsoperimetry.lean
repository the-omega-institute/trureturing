/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Classifies the largest induced edge counts in the square of a cycle. -/

import D5.S3.Combinatorics.Graph.Walks.MatchingCliqueCycle
import D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# Extremal induced subgraphs in the square of a cycle

The forward starts of edges of lengths one and two count each undirected
edge once. The deficit from twice the vertex count is the sum of the numbers
of occurrences of the cyclic membership patterns 01, 001 and 011.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PowerGraphs.CycleSquareIsoperimetry

open Finset
open D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation (graphPower)
open scoped Fin.NatCast

private abbrev Vertex (m : ℕ) := Fin (m + 6)

variable {m : ℕ}

private theorem val_natCast_of_lt {i : ℕ} (hi : i < m + 6) :
    ((i : Vertex m)).val = i := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]

private theorem small_cast_eq_iff {i j : ℕ} (hi : i < m + 6) (hj : j < m + 6) :
    (i : Vertex m) = (j : Vertex m) ↔ i = j := by
  rw [Fin.ext_iff, val_natCast_of_lt hi, val_natCast_of_lt hj]

private theorem one_ne_zero : (1 : Vertex m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 1 = 0 at hv
  omega

private theorem two_ne_zero : (2 : Vertex m) ≠ 0 := by
  simpa using (small_cast_eq_iff (m := m) (i := 2) (j := 0) (by omega) (by omega)).not

private theorem one_ne_two : (1 : Vertex m) ≠ 2 := by
  simpa using (small_cast_eq_iff (m := m) (i := 1) (j := 2) (by omega) (by omega)).not

private theorem add_one_one : (1 : Vertex m) + 1 = 2 := by
  rfl

private theorem three_ne_zero : (3 : Vertex m) ≠ 0 := by
  simpa using (small_cast_eq_iff (m := m) (i := 3) (j := 0) (by omega) (by omega)).not

private theorem four_ne_zero : (4 : Vertex m) ≠ 0 := by
  simpa using (small_cast_eq_iff (m := m) (i := 4) (j := 0) (by omega) (by omega)).not

/-- The shorter of the two directed cyclic distances. -/
private def cyclicDistance (x y : Vertex m) : ℕ :=
  min (y - x).val (x - y).val

private theorem cyclicDistance_eq_iff_of_le_two (x y : Vertex m)
    (d : ℕ) (hd : 0 < d) (h₂ : d ≤ 2) :
    cyclicDistance x y = d ↔ x + (d : Vertex m) = y ∨ y + (d : Vertex m) = x := by
  have hvd := val_natCast_of_lt (m := m) (i := d) (by omega)
  have val_eq (z : Vertex m) : z.val = d ↔ z = (d : Vertex m) := by
    rw [Fin.ext_iff, hvd]
  have opposite (u v : Vertex m) (h : u + (d : Vertex m) = v) : d ≤ (u - v).val := by
    have hdz : (d : Vertex m) ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [hvd, Fin.val_zero] at hv
      omega
    rw [← h, sub_add_cancel_left, Fin.val_neg, ite_eq_right hdz, hvd]
    omega
  unfold cyclicDistance
  constructor
  · intro h
    rcases min_choice (y - x).val (x - y).val with hmin | hmin
    · left
      have hz := (val_eq (y - x)).mp (hmin.symm.trans h)
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hz).symm
    · right
      have hz := (val_eq (x - y)).mp (hmin.symm.trans h)
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hz).symm
  · rintro (h | h)
    · have hv : (y - x).val = d := (val_eq _).mpr (by rw [← h, add_sub_cancel_left])
      rw [hv, min_eq_left (opposite x y h)]
    · have hv : (x - y).val = d := (val_eq _).mpr (by rw [← h, add_sub_cancel_left])
      rw [hv, min_eq_right (opposite y x h)]

private theorem cyclicDistance_eq_two_iff (x y : Vertex m) :
    cyclicDistance x y = 2 ↔ x + 2 = y ∨ y + 2 = x :=
  cyclicDistance_eq_iff_of_le_two x y 2 (by decide) (by decide)

private theorem cycleGraph_adj_iff (x y : Vertex m) :
    (SimpleGraph.cycleGraph (m + 6)).Adj x y ↔ x + 1 = y ∨ y + 1 = x := by
  rw [SimpleGraph.cycleGraph_adj]
  simp only [sub_eq_iff_eq_add, add_comm (1 : Vertex m), eq_comm (a := x),
    eq_comm (a := y)]
  tauto

private theorem add_step_ne_self (x : Vertex m) {d : Vertex m} (hd : d ≠ 0) :
    x + d ≠ x :=
  fun h => hd (add_left_cancel (h.trans (add_zero x).symm))

private theorem cycleGraph_edist_eq_two_iff (x y : Vertex m) :
    (SimpleGraph.cycleGraph (m + 6)).edist x y = 2 ↔ cyclicDistance x y = 2 := by
  let C := SimpleGraph.cycleGraph (m + 6)
  have hfinite : C.edist x y ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr (SimpleGraph.preconnected_cycleGraph x y)
  have hdist : C.dist x y = WellCoveredPowerCliqueProduct.cycleMetric (m + 6) x y :=
    MatchingCliqueCycle.cycle_distance (m + 3) x y
  change C.edist x y = 2 ↔ _
  rw [← ENat.natCast_toNat_eq_self.mpr hfinite]
  change (C.dist x y : ℕ∞) = (↑(2 : ℕ) : ℕ∞) ↔ _
  rw [Nat.cast_inj, hdist]
  unfold WellCoveredPowerCliqueProduct.cycleMetric Nat.dist cyclicDistance
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_trichotomy x y with h | h | h
  · have hv : x.val < y.val := h
    rw [Fin.coe_sub_iff_le.mpr (le_of_lt h), Fin.coe_sub_iff_lt.mpr h]
    omega
  · subst y
    simp
  · have hv : y.val < x.val := h
    rw [Fin.coe_sub_iff_le.mpr (le_of_lt h), Fin.coe_sub_iff_lt.mpr h, min_comm]
    omega

private theorem graphPower_adj_iff (x y : Vertex m) :
    (graphPower (SimpleGraph.cycleGraph (m + 6)) 2).Adj x y ↔
      x + 1 = y ∨ x + 2 = y ∨ y + 1 = x ∨ y + 2 = x := by
  let C := SimpleGraph.cycleGraph (m + 6)
  change (x ≠ y ∧ C.edist x y ≤ (2 : ℕ∞)) ↔ _
  have h₁ : C.edist x y = 1 ↔ x + 1 = y ∨ y + 1 = x :=
    SimpleGraph.edist_eq_one_iff_adj.trans (cycleGraph_adj_iff x y)
  have h₂ : C.edist x y = 2 ↔ x + 2 = y ∨ y + 2 = x :=
    (cycleGraph_edist_eq_two_iff x y).trans (cyclicDistance_eq_two_iff x y)
  have hd : (x ≠ y ∧ C.edist x y ≤ (2 : ℕ∞)) ↔ C.edist x y = 1 ∨ C.edist x y = 2 := by
    constructor
    · rintro ⟨hne, hle⟩
      by_cases h : C.edist x y = 2
      · exact Or.inr h
      · have hlt := lt_of_le_of_ne hle h
        have hle₁ : C.edist x y ≤ 1 := by
          rw [← one_add_one_eq_two] at hlt
          exact Order.le_of_lt_add_one hlt
        exact Or.inl (le_antisymm hle₁ (Order.one_le_iff_pos.mpr
          (C.edist_pos_of_ne hne)))
    · rintro (h | h)
      · exact ⟨(SimpleGraph.edist_eq_one_iff_adj.mp h).ne, h.trans_le (by decide)⟩
      · exact ⟨(SimpleGraph.edist_eq_two_iff.mp h).1, h.le⟩
  rw [hd, h₁, h₂]
  tauto

private local instance instCycleSquareDecidableAdj (m : ℕ) :
    DecidableRel (graphPower (SimpleGraph.cycleGraph (m + 6)) 2).Adj :=
  fun x y => decidable_of_iff _ (graphPower_adj_iff x y).symm

/-- The number of undirected edges induced by the vertex set in the square of the cycle. -/
noncomputable def edgeCount (U : Finset (Fin (m + 6))) : ℕ :=
  (((graphPower (SimpleGraph.cycleGraph (m + 6)) 2).induce
    (U : Set (Fin (m + 6)))).edgeFinset).card

/-- Count the vertices satisfying a decidable predicate. -/
def count (P : Vertex m → Prop) [DecidablePred P] : ℕ := (univ.filter P).card

private theorem count_congr {P Q : Vertex m → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : count P = count Q := by
  unfold count
  congr 1
  ext x
  simpa only [mem_filter, mem_univ, true_and] using h x

/-- Translating a predicate around the cycle preserves its count. -/
theorem count_add (P : Vertex m → Prop) [DecidablePred P] (d : Vertex m) :
    count (fun x => P (x + d)) = count P := by
  unfold count
  refine Finset.card_bij' (fun x _ => x + d) (fun y _ => y - d) ?_ ?_ ?_ ?_
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro y hy
    simpa only [mem_filter, mem_univ, true_and, sub_add_cancel] using hy
  · intro x _
    exact add_sub_cancel_right x d
  · intro y _
    exact sub_add_cancel y d

private theorem count_split (P Q : Vertex m → Prop) [DecidablePred P] [DecidablePred Q] :
    count (fun x => P x ∧ Q x) + count (fun x => P x ∧ ¬ Q x) = count P := by
  unfold count
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

private theorem count_le (P Q : Vertex m → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : count P ≤ count Q := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact h x hx

private theorem count_eq_zero_iff (P : Vertex m → Prop) [DecidablePred P] :
    count P = 0 ↔ ∀ x, ¬ P x := by
  simp only [count, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]

/-- Count starts of forward steps with both endpoints in the vertex set. -/
def stepEdges (U : Finset (Vertex m)) (d : Vertex m) : ℕ :=
  count (fun x => x ∈ U ∧ x + d ∈ U)

/-- Encode starts as undirected edges when twice the step is nonzero. -/
def edgeEmbedding (d : Vertex m) (hd : d + d ≠ 0) : Vertex m ↪ Sym2 (Vertex m) where
  toFun x := s(x, x + d)
  inj' := by
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨hxy, hyx⟩
    · exact hxy
    · exfalso
      apply hd
      have hh : x + (d + d) = x + 0 := by rw [← add_assoc, hyx, ← hxy, add_zero]
      exact add_left_cancel hh

private theorem double_one_ne_zero : (1 : Vertex m) + 1 ≠ 0 := by
  rw [add_one_one]
  exact two_ne_zero

private theorem double_two_ne_zero : (2 : Vertex m) + 2 ≠ 0 := by
  simpa only [show (2 : Vertex m) + 2 = 4 by rfl]
    using (four_ne_zero (m := m))

private theorem one_add_two_ne_zero : (1 : Vertex m) + 2 ≠ 0 := by
  simpa only [show (1 : Vertex m) + 2 = 3 by rfl]
    using (three_ne_zero (m := m))

private theorem edgeCount_eq_forward_counts (U : Finset (Vertex m)) :
    edgeCount U = stepEdges U 1 + stepEdges U 2 := by
  let e₁ := edgeEmbedding (1 : Vertex m) double_one_ne_zero
  let e₂ := edgeEmbedding (2 : Vertex m) double_two_ne_zero
  let S₁ := (univ.filter (fun x => x ∈ U ∧ x + 1 ∈ U)).map e₁
  let S₂ := (univ.filter (fun x => x ∈ U ∧ x + 2 ∈ U)).map e₂
  have disj : Disjoint S₁ S₂ := by
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨x, _, rfl⟩ := mem_map.mp h₁
    obtain ⟨y, _, hy⟩ := mem_map.mp h₂
    change s(y, y+2) = s(x, x+1) at hy
    rcases Sym2.eq_iff.mp hy with ⟨rfl, h⟩ | ⟨hxy, hyx⟩
    · exact one_ne_two (add_left_cancel h).symm
    · apply one_add_two_ne_zero (m := m)
      have hh : x + (1 + 2) = x + 0 := by rw [← add_assoc, ← hxy, hyx, add_zero]
      exact add_left_cancel hh
  have he :
      {e ∈ (graphPower (SimpleGraph.cycleGraph (m + 6)) 2).edgeFinset | e.toFinset ⊆ U} =
        S₁ ∪ S₂ := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_union,
        S₁, S₂, mem_map, mem_univ, true_and, graphPower_adj_iff]
      have hp : s(x, y).toFinset ⊆ U ↔ x ∈ U ∧ y ∈ U := by
        simp [Sym2.toFinset_mk_eq, insert_subset_iff]
      rw [hp]
      change ((_ ∨ _ ∨ _ ∨ _) ∧ _) ↔
        (∃ z, (z ∈ U ∧ z + 1 ∈ U) ∧ s(z,z+1) = s(x,y)) ∨
        (∃ z, (z ∈ U ∧ z + 2 ∈ U) ∧ s(z,z+2) = s(x,y))
      constructor
      · rintro ⟨h | h | h | h, hx, hy⟩
        · exact Or.inl ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩
        · exact Or.inr ⟨x, ⟨hx, h ▸ hy⟩, by rw [h]⟩
        · exact Or.inl ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩
        · exact Or.inr ⟨y, ⟨hy, h ▸ hx⟩, by rw [h, Sym2.eq_swap]⟩
      · rintro (⟨z, ⟨hz, hd⟩, he⟩ | ⟨z, ⟨hz, hd⟩, he⟩)
        all_goals
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals simp [hz, hd]
  unfold edgeCount
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset, he, card_union_of_disjoint disj]
  simp only [S₁, S₂, card_map, stepEdges, count]

private def rises (U : Finset (Vertex m)) : Finset (Vertex m) :=
  univ.filter (fun x => x ∉ U ∧ x + 1 ∈ U)

/-- Count the transitions from outside to inside the vertex set. -/
def b (U : Finset (Vertex m)) : ℕ := (rises U).card

/-- Count the cyclic membership pattern 001. -/
def p₀ (U : Finset (Vertex m)) : ℕ :=
  count (fun x => x ∉ U ∧ x + 1 ∉ U ∧ x + 2 ∈ U)

/-- Count the cyclic membership pattern 011. -/
def p₁ (U : Finset (Vertex m)) : ℕ :=
  count (fun x => x ∉ U ∧ x + 1 ∈ U ∧ x + 2 ∈ U)

/-- Count the cyclic membership pattern 010. -/
def isolated₁ (U : Finset (Vertex m)) : ℕ :=
  count (fun x => x ∉ U ∧ x + 1 ∈ U ∧ x + 2 ∉ U)

private theorem count_mem (U : Finset (Vertex m)) :
    count (fun x => x ∈ U) = U.card := by simp [count]

private theorem count_not_mem (U : Finset (Vertex m)) :
    count (fun x => x ∉ U) = Uᶜ.card := by
  have h : (univ.filter (fun x => x ∉ U)) = Uᶜ := by ext x; simp
  rw [count, h]

/-- Each member either follows another member or starts a run. -/
theorem edge₁_count (U : Finset (Vertex m)) :
    stepEdges U 1 + b U = U.card := by
  rw [← count_mem U, ← count_add (fun x => x ∈ U) 1,
    ← count_split (fun x => x + 1 ∈ U) (fun x => x ∈ U)]
  congr 1
  · apply count_congr
    intro x
    exact and_comm
  · apply count_congr
    intro x
    exact and_comm

/-- Split the two-step starts ending in the set by the first two memberships. -/
theorem edge₂_count (U : Finset (Vertex m)) :
    stepEdges U 2 + (p₀ U + p₁ U) = U.card := by
  let P : Vertex m → Prop := fun x => x + 2 ∈ U
  have h₁ : stepEdges U 2 + count (fun x => P x ∧ x ∉ U) = count P := by
    rw [← count_split P (fun x => x ∈ U)]
    congr 1
    apply count_congr
    intro x
    exact and_comm
  have h₂ : p₀ U + p₁ U = count (fun x => P x ∧ x ∉ U) := by
    rw [← count_split (fun x => P x ∧ x ∉ U) (fun x => x + 1 ∈ U), add_comm]
    congr 1 <;> (apply count_congr; intro x; dsimp [P]; tauto)
  rw [h₂, h₁, ← count_mem U]
  exact count_add (fun x => x ∈ U) 2

/-- Split the starts of runs according to whether the run is a singleton. -/
theorem b_eq_p₁_add_isolated (U : Finset (Vertex m)) :
    b U = p₁ U + isolated₁ U := by
  unfold b rises
  change count (fun x => x ∉ U ∧ x + 1 ∈ U) = _
  rw [← count_split (fun x => x ∉ U ∧ x + 1 ∈ U) (fun x => x + 2 ∈ U)]
  congr 1 <;> (apply count_congr; intro x; tauto)

/-- Exact deficit from twice the vertex count, written without truncated subtraction. -/
private theorem edge_deficit (U : Finset (Vertex m)) :
    edgeCount U + (b U + p₀ U + p₁ U) = 2 * U.card := by
  rw [edgeCount_eq_forward_counts]
  have h₁ := edge₁_count U
  have h₂ := edge₂_count U
  omega

/-- A predicate closed under adding one holds everywhere if it holds anywhere. -/
theorem forward_closed {P : Vertex m → Prop}
    (h : ∀ x, P x → P (x + 1)) {a : Vertex m} (ha : P a) (z : Vertex m) : P z := by
  have aux (i : ℕ) : P (a + (i : Vertex m)) := by
    induction i with
    | zero => simpa using ha
    | succ i ih => simpa [Nat.cast_succ, add_assoc] using h _ ih
  simpa using aux (z - a).val

private theorem backward_closed {P : Vertex m → Prop}
    (h : ∀ x, P x → P (x - 1)) {a : Vertex m} (ha : P a) (z : Vertex m) : P z := by
  have aux (i : ℕ) : P (a - (i : Vertex m)) := by
    induction i with
    | zero => simpa using ha
    | succ i ih => simpa [Nat.cast_succ, sub_sub] using h _ ih
  simpa using aux (a - z).val

/-- A nonempty proper vertex set has a transition from outside to inside. -/
theorem b_pos (U : Finset (Vertex m)) (hU : U.Nonempty) (hC : Uᶜ.Nonempty) :
    0 < b U := by
  by_contra! hb
  have hzero : count (fun x => x ∉ U ∧ x + 1 ∈ U) = 0 := Nat.eq_zero_of_le_zero hb
  have hstep : ∀ x, x ∉ U → x + 1 ∉ U := by
    intro x hx hy
    exact (count_eq_zero_iff _).mp hzero x ⟨hx, hy⟩
  obtain ⟨a, ha⟩ := hC
  obtain ⟨z, hz⟩ := hU
  exact forward_closed hstep (mem_compl.mp ha) z hz

private theorem p₀_zero_iff (U : Finset (Vertex m)) (hU : U.Nonempty) :
    p₀ U = 0 ↔ ∀ x, x ∉ U → x + 1 ∈ U := by
  rw [p₀, count_eq_zero_iff]
  constructor
  · intro hp a ha
    by_contra hna
    have hstep (x : Vertex m) (hx : x ∉ U ∧ x + 1 ∉ U) :
        x + 1 ∉ U ∧ (x + 1) + 1 ∉ U := by
      refine ⟨hx.2, ?_⟩
      intro h
      exact hp x ⟨hx.1, hx.2, by simpa only [add_assoc, add_one_one] using h⟩
    obtain ⟨z, hz⟩ := hU
    exact (forward_closed hstep ⟨ha, hna⟩ z).1 hz
  · intro h x hx
    exact hx.2.1 (h x hx.1)

/-- In a proper set, the pattern 011 is absent exactly when all members are isolated. -/
theorem p₁_zero_iff (U : Finset (Vertex m)) (hC : Uᶜ.Nonempty) :
    p₁ U = 0 ↔ ∀ x, x ∈ U → x + 1 ∉ U := by
  rw [p₁, count_eq_zero_iff]
  constructor
  · intro hp a ha hna
    have hstep (x : Vertex m) (hx : x ∈ U ∧ x + 1 ∈ U) :
        x - 1 ∈ U ∧ (x - 1) + 1 ∈ U := by
      refine ⟨?_, by simpa using hx.1⟩
      by_contra h
      apply hp (x - 1)
      refine ⟨h, by simpa using hx.1, ?_⟩
      simpa only [← add_one_one (m := m), ← add_assoc, sub_add_cancel] using hx.2
    obtain ⟨z, hz⟩ := hC
    exact (mem_compl.mp hz) (backward_closed hstep ⟨ha, hna⟩ z).1
  · intro h x hx
    exact h (x + 1) hx.2.1 (by simpa only [add_assoc, add_one_one] using hx.2.2)

private theorem b_eq_card_of_no_ones (U : Finset (Vertex m))
    (h : ∀ x, x ∈ U → x + 1 ∉ U) : b U = U.card := by
  have h₁ : stepEdges U 1 = 0 := (count_eq_zero_iff _).mpr fun x hx => h x hx.1 hx.2
  have he := edge₁_count U
  omega

private theorem b_eq_card_compl_of_no_zeros (U : Finset (Vertex m))
    (h : ∀ x, x ∉ U → x + 1 ∈ U) : b U = Uᶜ.card := by
  rw [← count_not_mem U,
    ← count_split (fun x => x ∉ U) (fun x => x + 1 ∈ U)]
  have hzero : count (fun x => x ∉ U ∧ x + 1 ∉ U) = 0 :=
    (count_eq_zero_iff _).mpr fun x hx => hx.2 (h x hx.1)
  change _ = _ + count (fun x => x ∉ U ∧ x + 1 ∉ U)
  rw [hzero, add_zero]
  rfl

private theorem card_compl_eq (U : Finset (Vertex m)) : Uᶜ.card = m + 6 - U.card := by
  simp [Finset.card_compl]

private theorem complement_nonempty (U : Finset (Vertex m)) (h : U.card ≤ m + 6 - 2) :
    Uᶜ.Nonempty :=
  Finset.card_pos.mp (by rw [card_compl_eq]; omega)

private theorem p₀_pos_of_b_eq_one (U : Finset (Vertex m))
    (hU : U.Nonempty) (h₂ : U.card ≤ m + 6 - 2) (hb : b U = 1) : 0 < p₀ U := by
  by_contra! hp
  have h := b_eq_card_compl_of_no_zeros U ((p₀_zero_iff U hU).mp (by omega))
  rw [card_compl_eq] at h
  omega

private theorem p₁_pos_of_b_le_two (U : Finset (Vertex m)) (hC : Uᶜ.Nonempty)
    (h₃ : 3 ≤ U.card) (hb : b U ≤ 2) : 0 < p₁ U := by
  by_contra! hp
  have h := b_eq_card_of_no_ones U ((p₁_zero_iff U hC).mp (by omega))
  omega

private theorem p₀_le_b (U : Finset (Vertex m)) : p₀ U ≤ b U := by
  have hs (x : Vertex m) : x + 1 + 1 = x + 2 := by rw [add_assoc, add_one_one]
  have hr := count_add (fun x : Vertex m => x ∉ U ∧ x + 1 ∈ U) 1
  change _ = b U at hr
  rw [← hr]
  apply count_le
  intro x hx
  exact ⟨hx.2.1, (hs x).symm ▸ hx.2.2⟩

private theorem upper_bound (U : Finset (Vertex m)) (h₃ : 3 ≤ U.card)
    (h₂ : U.card ≤ m + 6 - 2) : edgeCount U ≤ 2 * U.card - 3 := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hC := complement_nonempty U h₂
  have hb := b_pos U hU hC
  have he := edge_deficit U
  by_cases hb₁ : b U = 1
  · have := p₀_pos_of_b_eq_one U hU h₂ hb₁
    have := p₁_pos_of_b_le_two U hC h₃ (by omega)
    omega
  · by_cases hb₂ : b U = 2
    · have := p₁_pos_of_b_le_two U hC h₃ (by omega)
      omega
    · omega

/-- A translate of the first k vertices, with k equal to the cardinality of U. -/
def IsInterval (U : Finset (Fin (m + 6))) : Prop :=
  ∃ a : Fin (m + 6), ∀ i : Fin (m + 6), a + i ∈ U ↔ i.val < U.card

private theorem mem_rises {U : Finset (Vertex m)} {x : Vertex m} :
    x ∈ rises U ↔ x ∉ U ∧ x + 1 ∈ U := by
  simp [rises]

/-- A nonempty proper vertex set is an interval exactly when it starts one run. -/
theorem interval_iff_b_eq_one (U : Finset (Vertex m))
    (hk : 0 < U.card) (hK : U.card < m + 6) : IsInterval U ↔ b U = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    apply Finset.card_eq_one.mpr
    use a - 1
    ext x
    rw [mem_rises, mem_singleton]
    have hx : a + (x - a) = x := by abel
    have hs : a + ((x - a) + 1) = x + 1 := by rw [← add_assoc, hx]
    have h₁ := ha (x - a)
    have h₂ := ha ((x - a) + 1)
    rw [hx] at h₁
    rw [hs] at h₂
    rw [h₁, h₂]
    have hlast : x = a - 1 ↔ (x - a).val = m + 5 := by
      have heq : a - 1 - a = (-1 : Vertex m) := by abel
      have hv : ((-1 : Vertex m)).val = m + 5 := by
        rw [Fin.val_neg]
        change m + 6 - 1 = m + 5
        omega
      rw [← hv, ← Fin.ext_iff, ← heq]
      constructor
      · intro h
        rw [h]
      · intro h
        simpa only [sub_add_cancel, ← heq] using congrArg (fun z : Vertex m => z + a) h
    rw [hlast, Fin.val_add, Fin.val_one]
    have hi := (x - a).isLt
    by_cases hl : (x - a).val + 1 < m + 6
    · rw [Nat.mod_eq_of_lt hl]
      omega
    · have he : (x - a).val + 1 = m + 6 := by omega
      rw [he, Nat.mod_self]
      omega
  · intro hb
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hb
    let a := x + 1
    have hC : ∃ i : ℕ, i < m + 6 ∧ a + (i : Vertex m) ∉ U := by
      have hne : Uᶜ.Nonempty := Finset.card_pos.mp (by rw [card_compl_eq]; omega)
      obtain ⟨z, hz⟩ := hne
      refine ⟨(z - a).val, (z - a).isLt, ?_⟩
      simpa [show a + (z - a) = z by abel] using mem_compl.mp hz
    let t := Nat.find hC
    have ht := Nat.find_spec hC
    change t < m + 6 ∧ a + (t : Vertex m) ∉ U at ht
    have htail (i : ℕ) (hti : t ≤ i) (hi : i < m + 6) : a + (i : Vertex m) ∉ U := by
      induction i, hti using Nat.le_induction with
      | base => exact ht.2
      | succ j hj ih =>
        intro hmem
        have hnext : (a + (j : Vertex m)) + 1 ∈ U := by
          simpa only [Nat.cast_succ, add_assoc] using hmem
        have hr : a + (j : Vertex m) ∈ rises U :=
          mem_rises.mpr ⟨ih (by omega), hnext⟩
        have he : a + ((j + 1 : ℕ) : Vertex m) = a := calc
          a + ((j + 1 : ℕ) : Vertex m) = (a + (j : Vertex m)) + 1 := by
            simp only [Nat.cast_succ, add_assoc]
          _ = a := by
            rw [hx, mem_singleton] at hr
            exact congrArg (fun z : Vertex m => z + 1) hr
        have hz : (((j + 1 : ℕ) : Vertex m)) = 0 :=
          add_left_cancel (he.trans (add_zero _).symm)
        have hv := congrArg Fin.val hz
        rw [val_natCast_of_lt hi] at hv
        change j + 1 = 0 at hv
        omega
    have hcut (i : Vertex m) : a + i ∈ U ↔ i.val < t := by
      constructor
      · intro h
        by_contra! hi
        exact htail i.val hi i.isLt (by simpa using h)
      · intro hi
        by_contra h
        have hf := Nat.find_min' hC (m := i.val) ⟨i.isLt, by simpa using h⟩
        omega
    let tf : Vertex m := ⟨t, ht.1⟩
    have hcard : U.card = t := calc
      U.card = count (fun i => i + a ∈ U) := by
        exact ((count_add (fun x : Vertex m => x ∈ U) a).trans (count_mem U)).symm
      _ = (Finset.Iio tf).card := by
        unfold count
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def, tf]
        simpa only [add_comm i a] using hcut i
      _ = t := Fin.card_Iio tf
    exact ⟨a, fun i => (hcut i).trans (by rw [hcard])⟩

/-- The complement consists of two vertices at cyclic distance two. -/
def IsOmittedPair (U : Finset (Fin (m + 6))) : Prop :=
  U.card = m + 6 - 2 ∧
    ∃ x y : Fin (m + 6), Uᶜ = {x, y} ∧ (SimpleGraph.cycleGraph (m + 6)).edist x y = 2

private theorem pair_of_deficit (U : Finset (Vertex m)) (hU : U.Nonempty)
    (hb : b U = 2) (h₀ : p₀ U = 0) (h₁ : p₁ U = 1) : IsOmittedPair U := by
  have hc : Uᶜ.card = 2 :=
    (b_eq_card_compl_of_no_zeros U ((p₀_zero_iff U hU).mp h₀)).symm.trans hb
  have hk := hc
  rw [card_compl_eq] at hk
  have hi := b_eq_p₁_add_isolated U
  have hpos : 0 < isolated₁ U := by omega
  unfold isolated₁ count at hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hx
  have hpair : ({x, x + 2} : Finset (Vertex m)) = Uᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · simp [insert_subset_iff, hx.1, hx.2.2]
    · rw [Finset.card_pair (add_step_ne_self x two_ne_zero).symm, hc]
  refine ⟨by omega, x, x + 2, hpair.symm, ?_⟩
  exact (cycleGraph_edist_eq_two_iff _ _).mpr ((cyclicDistance_eq_two_iff _ _).mpr (Or.inl rfl))

private theorem pair_form (U : Finset (Vertex m)) (h : IsOmittedPair U) :
    ∃ a : Vertex m, Uᶜ = {a, a + 2} := by
  obtain ⟨_, x, y, hpair, hdist⟩ := h
  have hcyclic := (cycleGraph_edist_eq_two_iff x y).mp hdist
  rcases (cyclicDistance_eq_two_iff x y).mp hcyclic with hxy | hyx
  · exact ⟨x, hxy ▸ hpair⟩
  · refine ⟨y, ?_⟩
    rw [← hyx] at hpair
    simpa [Finset.pair_comm] using hpair

private theorem pair_deficit (U : Finset (Vertex m)) (hU : U.Nonempty) (hp : IsOmittedPair U) :
    b U = 2 ∧ p₀ U = 0 ∧ p₁ U = 1 := by
  obtain ⟨a, ha⟩ := pair_form U hp
  have hpair (x : Vertex m) : x ∉ U ↔ x = a ∨ x = a + 2 := by
    rw [← mem_compl, ha, mem_insert, mem_singleton]
  have hn (x : Vertex m) (hx : x ∉ U) : x + 1 ∈ U := by
    by_contra hy
    rcases (hpair x).mp hx with h | h <;> subst x
    · rcases (hpair _).mp hy with h | h
      · exact add_step_ne_self a one_ne_zero h
      · exact one_ne_two (add_left_cancel h)
    · rcases (hpair _).mp hy with h | h
      · rw [add_assoc, add_comm (2 : Vertex m)] at h
        exact add_step_ne_self a one_add_two_ne_zero h
      · exact add_step_ne_self (a + 2) one_ne_zero h
  have hb := b_eq_card_compl_of_no_zeros U hn
  rw [ha, Finset.card_pair (add_step_ne_self a two_ne_zero).symm] at hb
  have h₀ := (p₀_zero_iff U hU).mpr hn
  have hiso : isolated₁ U = 1 := by
    unfold isolated₁ count
    apply Finset.card_eq_one.mpr
    use a
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      rcases (hpair x).mp hx.1 with h | h
      · exact h
      · exfalso
        subst x
        rcases (hpair _).mp hx.2.2 with he | he
        · rw [add_assoc] at he
          exact add_step_ne_self a double_two_ne_zero he
        · exact add_step_ne_self (a + 2) two_ne_zero he
    · intro h
      subst x
      refine ⟨(hpair a).mpr (Or.inl rfl), ?_, (hpair (a + 2)).mpr (Or.inr rfl)⟩
      exact hn a ((hpair a).mpr (Or.inl rfl))
  have hi := b_eq_p₁_add_isolated U
  exact ⟨hb, h₀, by omega⟩

/-- The two alternating triples in the six-cycle. -/
def IsAlternatingTriple (U : Finset (Fin (m + 6))) : Prop :=
  m + 6 = 6 ∧ U.card = 3 ∧
    ∃ a : Fin (m + 6), U = {a, a + 2, a + 4}

private def evenOffsets : Finset (Vertex 0) := {0, 2, 4}

private theorem evenOffsets_alternate :
    ∀ i : Vertex 0, i + 1 ∈ evenOffsets ↔ i ∉ evenOffsets := by decide

private theorem mem_translated_evenOffsets (a i : Vertex 0) :
    a + i ∈ ({a, a + 2, a + 4} : Finset (Vertex 0)) ↔ i ∈ evenOffsets := by
  simp [evenOffsets]

private theorem alternating_fin6 (U : Finset (Vertex 0)) (hU : U.Nonempty) :
    (∀ x, x + 1 ∈ U ↔ x ∉ U) ↔ ∃ a : Vertex 0, U = {a, a + 2, a + 4} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hU
    have h₀ : a + (0 : Vertex 0) ∈ U ↔ (0 : Vertex 0) ∈ evenOffsets := by
      simp [ha, evenOffsets]
    have hstep (i : Vertex 0) (hi : a + i ∈ U ↔ i ∈ evenOffsets) :
        a + (i + 1) ∈ U ↔ i + 1 ∈ evenOffsets := by
      rw [← add_assoc, h, evenOffsets_alternate, hi]
    refine ⟨a, ?_⟩
    ext x
    have hx : a + (x - a) = x := by abel
    have he := forward_closed hstep h₀ (x - a)
    have hm := mem_translated_evenOffsets a (x - a)
    rw [hx] at he hm
    exact he.trans hm.symm
  · rintro ⟨a, rfl⟩ x
    have hx : a + (x - a) = x := by abel
    have hxs : a + ((x - a) + 1) = x + 1 := by rw [← add_assoc, hx]
    rw [← hxs, mem_translated_evenOffsets, evenOffsets_alternate,
      ← mem_translated_evenOffsets a (x - a), hx]

private theorem alternating_of_deficit (U : Finset (Vertex m)) (hU : U.Nonempty)
    (hC : Uᶜ.Nonempty) (hb : b U = 3) (h₀ : p₀ U = 0) (h₁ : p₁ U = 0) :
    IsAlternatingTriple U := by
  have hno₀ := (p₀_zero_iff U hU).mp h₀
  have hno₁ := (p₁_zero_iff U hC).mp h₁
  have hcard := b_eq_card_of_no_ones U hno₁
  have hcardC := b_eq_card_compl_of_no_zeros U hno₀
  rw [card_compl_eq] at hcardC
  have he : m = 0 := by omega
  subst m
  refine ⟨rfl, by omega, (alternating_fin6 U hU).mp ?_⟩
  intro x
  exact ⟨fun hx h => hno₁ x h hx, hno₀ x⟩

private theorem alternating_deficit (U : Finset (Vertex m)) (hU : U.Nonempty)
    (hC : Uᶜ.Nonempty) (ha : IsAlternatingTriple U) :
    b U = 3 ∧ p₀ U = 0 ∧ p₁ U = 0 := by
  obtain ⟨hn, hk, ha⟩ := ha
  have he : m = 0 := by omega
  subst m
  have halt := (alternating_fin6 U hU).mpr ha
  have hno₁ (x : Vertex 0) (hx : x ∈ U) : x + 1 ∉ U :=
    fun hy => (halt x).mp hy hx
  exact ⟨(b_eq_card_of_no_ones U hno₁).trans hk,
    (p₀_zero_iff U hU).mpr (fun x => (halt x).mpr), (p₁_zero_iff U hC).mpr hno₁⟩

/-- For every cycle of size n = m + 6, these are all the subsets attaining the bound. -/
private theorem equality_iff (U : Finset (Vertex m)) (h₃ : 3 ≤ U.card)
    (h₂ : U.card ≤ m + 6 - 2) :
    edgeCount U = 2 * U.card - 3 ↔
      IsInterval U ∨ IsOmittedPair U ∨ IsAlternatingTriple U := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hC := complement_nonempty U h₂
  have hb := b_pos U hU hC
  have he := edge_deficit U
  have hint := interval_iff_b_eq_one U (by omega) (by omega)
  constructor
  · intro h
    by_cases hb₁ : b U = 1
    · exact Or.inl (hint.mpr hb₁)
    · by_cases hb₂ : b U = 2
      · have hp := p₁_pos_of_b_le_two U hC h₃ (by omega)
        exact Or.inr (Or.inl (pair_of_deficit U hU hb₂ (by omega) (by omega)))
      · exact Or.inr (Or.inr (alternating_of_deficit U hU hC (by omega) (by omega) (by omega)))
  · rintro (h | h | h)
    · have hb₁ := hint.mp h
      have h₀ := p₀_pos_of_b_eq_one U hU h₂ hb₁
      have h₀' := p₀_le_b U
      have h₁ := p₁_pos_of_b_le_two U hC h₃ (by omega)
      have h₁' := b_eq_p₁_add_isolated U
      omega
    · obtain ⟨hb₂, h₀, h₁⟩ := pair_deficit U hU h
      omega
    · obtain ⟨hb₃, h₀, h₁⟩ := alternating_deficit U hU hC h
      omega

/-- The upper bound and both directions of the equality classification for the square of a cycle. -/
theorem classification (U : Finset (Fin (m + 6))) (h₃ : 3 ≤ U.card)
    (h₂ : U.card ≤ m + 6 - 2) :
    edgeCount U ≤ 2 * U.card - 3 ∧
      (edgeCount U = 2 * U.card - 3 ↔
        IsInterval U ∨ IsOmittedPair U ∨ IsAlternatingTriple U) :=
  ⟨upper_bound U h₃ h₂, equality_iff U h₃ h₂⟩

/-- A consecutive interval attains the bound for each admissible size. -/
theorem attains_bound (m k : ℕ) (h₃ : 3 ≤ k) (h₂ : k ≤ m + 6 - 2) :
    ∃ U : Finset (Fin (m + 6)), U.card = k ∧ edgeCount U = 2 * k - 3 := by
  let endpoint : Vertex m := ⟨k, by omega⟩
  let U := Finset.Iio endpoint
  have hcard : U.card = k := Fin.card_Iio endpoint
  have hinterval : IsInterval U := by
    use 0
    intro i
    rw [zero_add, hcard]
    exact Finset.mem_Iio
  exact ⟨U, hcard, by
    rw [← hcard]
    exact (equality_iff U (hcard ▸ h₃) (hcard ▸ h₂)).mpr (Or.inl hinterval)⟩

end D5.S3.Combinatorics.Graph.PowerGraphs.CycleSquareIsoperimetry
