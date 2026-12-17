/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: [lit/cicerone2026faultvisibility]
   utility: none
   digest: Exact high-fault mutual visibility of the two-element Kneser graph. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
import D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting

/-! Omega original.

Transfer the sharp threshold-two count to the original shortest-path
predicate in the high-fault range of Cicerone's Problem 1.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open CiceroneHighFaultMutualCounting (mutualValue)

/-- The high-fault mutual maximum in Cicerone's Problem 1, measured using shortest
paths of the original two-element Kneser graph. -/
theorem mutual_source_exact (n r : ℕ) (hn : 7 ≤ n) (hr : 2 * r + 3 ≤ n) :
    IsGreatest
      {q : ℕ | ∃ X : Finset (Kneser.Vertex n 2), X.card = q ∧
        MutualShortest X (commonNeighborCount n - 1 - r)}
      (mutualValue n r) := by
  have hkr := (high_fault_parameters hn hr).1
  have h5 : 5 ≤ n := by omega
  have feasible_sizes :
      {q : ℕ | ∃ X : Finset (Kneser.Vertex n 2), X.card = q ∧
        MutualShortest X (commonNeighborCount n - 1 - r)} =
      {q : ℕ | ∃ X : Finset (Kneser.Vertex n 2), X.card = q ∧ TripleFeasible X 2 r} := by
    ext q
    simp only [Set.mem_ofPred_eq, mutual_shortest_bridge h5 _ hkr]
  rw [feasible_sizes]
  exact CiceroneHighFaultMutualCounting.mutual_exact n r hn hr

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
