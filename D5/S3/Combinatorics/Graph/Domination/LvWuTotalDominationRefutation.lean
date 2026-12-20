/- GID: D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.claim; result=D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.result; claim=D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.claim
   digest: A common-neighbor pair count obstructs total [1,2]-domination in a connected four-regular graph of order eleven. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Total [1,2]-domination in four-regular graphs

The claim is Lv and Wu, *Total [1,2]-domination in graphs*,
arXiv:1503.04939v1, §5, Conjecture 2. The obstruction counts ordered
pairs of distinct selected vertices with a common open neighbor.
-/

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation

/-- The selected vertices in the open neighborhood of x. -/
def selectedNeighbors {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

def IsTotalOneTwoSet {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∀ x, 1 ≤ (selectedNeighbors G S x).card ∧ (selectedNeighbors G S x).card ≤ 2

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

omit [DecidableEq V] in
private theorem card_commonNeighbors_eq_filter (p q : V) :
    Fintype.card (G.commonNeighbors p q) =
      (univ.filter (fun x => G.Adj x p ∧ G.Adj x q)).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact and_congr (G.adj_comm p x) (G.adj_comm q x)

/-- Count triples consisting of a center and an ordered pair of distinct selected neighbors. -/
theorem sum_commonNeighbor_card :
    (∑ p ∈ S, ∑ q ∈ S.erase p, Fintype.card (G.commonNeighbors p q)) =
      ∑ x : V, (selectedNeighbors G S x).card * ((selectedNeighbors G S x).card - 1) := by
  have row (x : V) :
      (∑ p ∈ S, ∑ q ∈ S.erase p, if G.Adj x p ∧ G.Adj x q then 1 else 0) =
        (selectedNeighbors G S x).card * ((selectedNeighbors G S x).card - 1) := by
    let T := selectedNeighbors G S x
    calc
      _ = ∑ p ∈ S, if G.Adj x p then
            ∑ q ∈ S.erase p, if G.Adj x q then 1 else 0 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro p _
        by_cases hp : G.Adj x p <;> simp [hp]
      _ = ∑ p ∈ T, (T.erase p).card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1
        ext q
        simp [T, selectedNeighbors, and_assoc]
      _ = T.card * (T.card - 1) := by
        refine Finset.sum_const_nat ?_
        intro p hp
        exact Finset.card_erase_of_mem hp
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S.erase p, ∑ x : V,
          if G.Adj x p ∧ G.Adj x q then 1 else 0 := by
      simp only [card_commonNeighbors_eq_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ x : V, ∑ q ∈ S.erase p,
          if G.Adj x p ∧ G.Adj x q then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro p _
      exact Finset.sum_comm
    _ = ∑ x : V, ∑ p ∈ S, ∑ q ∈ S.erase p,
          if G.Adj x p ∧ G.Adj x q then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun x _ => row x)

omit [DecidableEq V] in
/-- Count incidences of a vertex with a selected neighbor. -/
private theorem sum_selectedNeighbors_card :
    (∑ x : V, (selectedNeighbors G S x).card) = ∑ p ∈ S, G.degree p := by
  calc
    _ = ∑ x : V, ∑ p ∈ S, if G.Adj x p then 1 else 0 := by
      simp only [selectedNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ x : V, if G.Adj x p then 1 else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [SimpleGraph.degree, G.neighborFinset_eq_filter, Finset.card_eq_sum_ones,
        Finset.sum_filter]
      exact Finset.sum_congr rfl (fun x _ => if_congr (G.adj_comm x p) rfl rfl)

/-- An order bound for a regular graph with a total [1,2]-set whose distinct pairs
all have a common open neighbor. -/
theorem order_bound_of_commonNeighbors {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hS : IsTotalOneTwoSet G S)
    (hcommon : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ x, G.Adj p x ∧ G.Adj q x) :
    8 * Fintype.card V ≤ (2 * d + 1)^2 := by
  let r (x : V) := (selectedNeighbors G S x).card
  have hsum : (∑ x : V, r x) = d * S.card := by
    change (∑ x : V, (selectedNeighbors G S x).card) = _
    rw [sum_selectedNeighbors_card]
    simp [hreg.degree_eq, Nat.mul_comm]
  have hcounts (x : V) : r x * (r x - 1) + 2 = 2 * r x := by
    obtain ⟨hmin, hmax⟩ := hS x
    change 1 ≤ r x at hmin
    change r x ≤ 2 at hmax
    have hcases : r x = 1 ∨ r x = 2 := by omega
    rcases hcases with h | h <;> simp [h]
  have hpairs : S.card * (S.card - 1) ≤ ∑ x : V, r x * (r x - 1) := by
    calc
      _ = ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 : ℕ) := by
        symm
        refine Finset.sum_const_nat ?_
        intro p hp
        simpa using Finset.card_erase_of_mem hp
      _ ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, Fintype.card (G.commonNeighbors p q) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
        obtain ⟨x, hpx, hqx⟩ := hcommon p hp q hqS hne.symm
        exact Fintype.card_pos_iff.mpr ⟨⟨x, G.mem_commonNeighbors.mpr ⟨hpx, hqx⟩⟩⟩
      _ = _ := sum_commonNeighbor_card G S
  have htotals : (∑ x : V, r x * (r x - 1)) + 2 * Fintype.card V = 2 * (d * S.card) := by
    calc
      _ = ∑ x : V, (r x * (r x - 1) + 2) := by
        rw [Finset.sum_add_distrib]
        simp [Nat.mul_comm]
      _ = ∑ x : V, 2 * r x := Finset.sum_congr rfl (fun x _ => hcounts x)
      _ = _ := by rw [← Finset.mul_sum, hsum]
  let s := S.card
  let n := Fintype.card V
  have hsub : s * (s - 1) + s = s * s := by
    cases s with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hquadratic : s * s + 2 * n ≤ 2 * (d * s) + s := by
    change s * (s - 1) ≤ _ at hpairs
    change _ + 2 * n = 2 * (d * s) at htotals
    omega
  have hquadraticInt : (s : ℤ) * s + 2 * (n : ℤ) ≤ 2 * ((d : ℤ) * s) + s := by
    exact_mod_cast hquadratic
  have hbound : 8 * (n : ℤ) ≤ (2 * (d : ℤ) + 1)^2 := by
    nlinarith [sq_nonneg (2 * (s : ℤ) - (2 * (d : ℤ) + 1))]
  exact_mod_cast hbound

end Counting

/-- The conjecture, with the strict inequality on the minimum expressed by a
witnessing set of smaller cardinality. Enumerating by Fin n represents the
quantification over finite simple graphs up to relabeling. -/
def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 → ∃ S : Finset (Fin n), S.card < n ∧ IsTotalOneTwoSet G S

/-- The rows are indexed by u, v, c₁, c₂, c₃, a₁, a₂, a₃, b₁, b₂, b₃. -/
private def counterexampleNeighbors (p : Fin 11) : Finset (Fin 11) :=
  match p.val with
  | 0 => {1, 2, 3, 4}
  | 1 => {0, 2, 3, 4}
  | 2 => {0, 1, 5, 8}
  | 3 => {0, 1, 6, 9}
  | 4 => {0, 1, 7, 10}
  | 5 => {2, 6, 7, 8}
  | 6 => {3, 5, 7, 9}
  | 7 => {4, 5, 6, 10}
  | 8 => {2, 5, 9, 10}
  | 9 => {3, 6, 8, 10}
  | _ => {4, 7, 8, 9}

private def counterexampleAdj (p q : Fin 11) : Prop :=
  q ∈ counterexampleNeighbors p

private instance : DecidableRel counterexampleAdj :=
  fun p q => inferInstanceAs (Decidable (q ∈ counterexampleNeighbors p))

def counterexample : SimpleGraph (Fin 11) where
  Adj := counterexampleAdj
  symm := ⟨by
    have h : ∀ p q : Fin 11, counterexampleAdj p q → counterexampleAdj q p := by decide
    exact h⟩
  loopless := ⟨by
    have h : ∀ p : Fin 11, ¬ counterexampleAdj p p := by decide
    exact h⟩

instance : DecidableRel counterexample.Adj :=
  inferInstanceAs (DecidableRel counterexampleAdj)

theorem counterexample_regular : ∀ p : Fin 11, (counterexample.neighborFinset p).card = 4 := by
  change ∀ p : Fin 11, counterexample.degree p = 4
  decide

/-- The finite common-neighbor fact used in the obstruction. -/
theorem counterexample_commonNeighbors :
    ∀ p q : Fin 11, p ≠ q → ∃ x, counterexample.Adj p x ∧ counterexample.Adj q x := by
  decide

theorem counterexample_no_totalOneTwoSet (S : Finset (Fin 11)) :
    ¬ (∀ x : Fin 11, 1 ≤ (selectedNeighbors counterexample S x).card ∧
      (selectedNeighbors counterexample S x).card ≤ 2) := by
  intro hS
  have h := order_bound_of_commonNeighbors counterexample S counterexample_regular hS
    (fun p _ q _ hpq => counterexample_commonNeighbors p q hpq)
  norm_num at h

theorem result : ¬ claim := by
  intro h
  obtain ⟨S, _, hS⟩ := h 11 counterexample counterexample_regular
  exact counterexample_no_totalOneTwoSet S hS

end D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
