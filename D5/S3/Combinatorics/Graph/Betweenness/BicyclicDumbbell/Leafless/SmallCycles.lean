/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/SmallCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Calculate betweenness on the short end cycles. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Scores
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Cycle

open SimpleGraph Finset MostafaGeometry MostafaWedge
open scoped BigOperators

namespace MostafaBarbell

def cycleScoreTable (n : ℕ) : ℚ :=
  match n with
  | 4 => 1/2
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | _ => 0

private def shortDist {n : ℕ} (a b : Fin n) : ℕ :=
  if a = b then 0 else if (cycleGraph n).Adj a b then 1
  else if ((cycleGraph n).finsetWalkLength 2 a b).Nonempty then 2 else 3

private theorem shortDist_spec {n : ℕ} (hex : ∀ a b : Fin n,
    ((cycleGraph n).finsetWalkLength (shortDist a b) a b).Nonempty) (a b : Fin n) :
    (cycleGraph n).dist a b = shortDist a b := by
  obtain ⟨w, hw⟩ := hex a b
  have hwlen := mem_finsetWalkLength_iff.mp hw
  have hle := (cycleGraph n).dist_le w
  rw [hwlen] at hle
  obtain ⟨q, hq⟩ := w.reachable.exists_walk_length_eq_dist
  have h0 : ¬ a = b → 0 < (cycleGraph n).dist a b := fun h =>
    (Nat.pos_of_ne_zero (dist_ne_zero_iff_ne_and_reachable.mpr ⟨h, w.reachable⟩))
  have h1 : ¬ (cycleGraph n).Adj a b → (cycleGraph n).dist a b ≠ 1 :=
    fun h he => h (dist_eq_one_iff_adj.mp he)
  have h2 : ¬ ((cycleGraph n).finsetWalkLength 2 a b).Nonempty →
      (cycleGraph n).dist a b ≠ 2 :=
    fun h he => h ⟨q, mem_finsetWalkLength_iff.mpr (hq.trans he)⟩
  unfold shortDist at hle ⊢
  split_ifs at hle ⊢ with h h' h''
  · omega
  · have := h0 h
    omega
  · have := h0 h
    have := h1 h'
    omega
  · have := h0 h
    have := h1 h'
    have := h2 h''
    omega

private def shortFraction {n : ℕ} (x a b : Fin n) : ℚ :=
  let walks := (cycleGraph n).finsetWalkLength (shortDist a b) a b
  ((walks.filter fun q => x ∈ q.support).card : ℚ) / walks.card

private def shortScore {n : ℕ} (x : Fin n) : ℚ :=
  ∑ p ∈ (endpointPairs x), shortFraction x p.1 p.2

private theorem shortScore_spec {n : ℕ} (hex : ∀ a b : Fin n,
    ((cycleGraph n).finsetWalkLength (shortDist a b) a b).Nonempty) (x : Fin n) :
    MostafaSpearmanGraph.betweenness (cycleGraph n) x = shortScore x := by
  rw [MostafaSpearmanGraph.betweenness_eq_ordered]
  unfold MostafaGeometry.betweenness shortScore
  apply sum_congr rfl
  intro p _
  unfold pathFraction throughCount geodesics shortFraction
  rw [shortDist_spec hex]

noncomputable def eligibleOnCycle {n : ℕ} (u x : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun a => a ≠ x ∧ a ≠ u ∧
    (cycleGraph n).dist a u = (cycleGraph n).dist a x + (cycleGraph n).dist x u

@[simp] theorem mem_eligibleOnCycle {n : ℕ} {a u x : Fin n} :
    a ∈ eligibleOnCycle u x ↔ a ≠ x ∧ a ≠ u ∧
      (cycleGraph n).dist a u = (cycleGraph n).dist a x + (cycleGraph n).dist x u := by
  classical simp [eligibleOnCycle]

private def shortEligible {n : ℕ} (u x : Fin n) : Finset (Fin n) :=
  univ.filter fun a => a ≠ x ∧ a ≠ u ∧ shortDist a u = shortDist a x + shortDist x u

private theorem shortEligible_spec {n : ℕ} (hex : ∀ a b : Fin n,
    ((cycleGraph n).finsetWalkLength (shortDist a b) a b).Nonempty) (u x : Fin n) :
    eligibleOnCycle u x = shortEligible u x := by
  ext
  simp [shortEligible, shortDist_spec hex]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem short_exists {n : ℕ} (h₃ : 3 ≤ n) (h₇ : n ≤ 7) :
    ∀ a b : Fin n, ((cycleGraph n).finsetWalkLength (shortDist a b) a b).Nonempty := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem small_cycle_score {n : ℕ} (h₃ : 3 ≤ n) (h₇ : n ≤ 7) (x : Fin n) :
    MostafaSpearmanGraph.betweenness (cycleGraph n) x = cycleScoreTable n := by
  rw [shortScore_spec (short_exists h₃ h₇)]
  revert x
  interval_cases n <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem small_cycle_eligible {n : ℕ} (h₃ : 3 ≤ n) (h₇ : n ≤ 7)
    (u x : Fin n) (hux : x ≠ u) :
    (eligibleOnCycle u x).card ≤ if n = 3 then 0 else 2 := by
  rw [shortEligible_spec (short_exists h₃ h₇)]
  revert u x
  interval_cases n <;> decide +kernel

end MostafaBarbell
