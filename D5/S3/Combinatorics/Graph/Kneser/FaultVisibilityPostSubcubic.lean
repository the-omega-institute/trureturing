/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubic
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact outer Kneser visibility on the post-subcubic fault interval. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree

/-! Omega original.

The post-subcubic interval of Cicerone's Problem 1 (arXiv:2612.20000v1)
has three exact outer visibility values. The first branch includes its
second fault value precisely at odd orders.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree

open Finset DegreeTriple
open scoped BigOperators UpperBound

open private
  ActiveTripleTouchCap
  maxDegree_le_touchCap
  degree_add_degree_le_of_outside_closedNeighbors
  sum_degree_le_of_pair_cap_at_one
  twice_sum_degree_le_of_pair_cap
  order_le_of_middle_excess
  order_le_of_large_excess
  degree_add_degree_le_of_dense_touchCap
  halfDegree_lt_commonNeighborCount
  outerShortest_attains_variableDegree
  from D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem maxDegree_le_of_activeTripleTouchCap {d r : ℕ} (hd : 3 ≤ d) (hr : r ≤ 2)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + r))
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card) : G.maxDegree ≤ d + r := by
  prove_max_degree_touch_cap

private theorem edgeCount_le_of_activeTripleTouchCap_zero {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d)) :
    G.edgeFinset.card ≤ d * Fintype.card V / 2 := by
  prove_edge_count_touch_cap_zero

private theorem edgeCount_le_of_activeTripleTouchCap_one {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + 1)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + (d + 2)) / 2 := by
  prove_edge_count_touch_cap_one

private theorem edgeCount_le_of_activeTripleTouchCap_two {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + 2)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + 2 * (d + 2)) / 2 := by
  prove_edge_count_touch_cap_two

end Graph

private theorem outerShortest_card_le_variableDegree {n d k : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < n)
    (hlo : d * n / 2 - 3 * d ≤ k)
    (hhi : k < (d + 1) * n / 2 - 3 * (d + 1))
    {X : Finset (Edge n)} (hX : OuterShortest X k) :
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    X.card ≤ n.choose 2 -
      (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3) := by
  prove_outer_card_le

/-- Exact outer visibility for the post-subcubic interval of Problem 1. -/
theorem outerShortest_postSubcubic_exact {n k : ℕ} (hn : 61 ≤ n)
    (hlo : 3 * n / 2 < k + 10) (hhi : k + 13 ≤ 2 * n) :
    let j := k + 10 - 3 * n / 2
    IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
      (n.choose 2 -
        (if j = 1 ∨ (j = 2 ∧ n % 2 = 1) then k + 11
         else if j ≤ 3 then k + 12 else k + 13)) := by
  let j := k + 10 - 3 * n / 2
  change IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
    (n.choose 2 -
      (if j = 1 ∨ (j = 2 ∧ n % 2 = 1) then k + 11
       else if j ≤ 3 then k + 12 else k + 13))
  have horder : 6 * 3 + 24 < n := by omega
  have hlower : 3 * n / 2 - 3 * 3 ≤ k := by omega
  have hupper : k < (3 + 1) * n / 2 - 3 * (3 + 1) := by omega
  have hfirst : (k + 11 ≤ (3 * n + 5) / 2) ↔ j = 1 ∨ (j = 2 ∧ n % 2 = 1) := by
    dsimp [j]
    omega
  have hsecond : (k + 12 ≤ (3 * n + 10) / 2) ↔ j ≤ 3 := by
    dsimp [j]
    omega
  have hexact : IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
      (n.choose 2 -
        (if k + 11 ≤ (3 * n + 5) / 2 then k + 11
         else if k + 12 ≤ (3 * n + 10) / 2 then k + 12 else k + 13)) :=
    ⟨outerShortest_attains_variableDegree (d := 3) horder hupper, by
      rintro _ ⟨X, rfl, hX⟩
      exact outerShortest_card_le_variableDegree (d := 3) (by decide) horder hlower hupper hX⟩
  simpa only [hfirst, hsecond] using hexact

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree
