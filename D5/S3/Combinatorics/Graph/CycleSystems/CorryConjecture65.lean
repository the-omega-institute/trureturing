/- GID: D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim; result=D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result; claim=D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim
   digest: The 24-blade triangular windmill beats the 49-vertex book. -/

import D5.S3.Combinatorics.Graph.CycleSystems.BookTrees
import D5.S3.Combinatorics.Graph.CycleSystems.Windmill
import Batteries.Tactic.OpenPrivate

/-! Corry et al., arXiv:2509.11460v1, Conjecture 6.5. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private WindVertex fan fan_connected fan_vertices Earlier fanEmbedding
  from D5.S3.Combinatorics.Graph.CycleSystems.Windmill

open SimpleGraph

/-- The comparison ranges over all finite simple graphs of the specified order. -/
def Conjecture65Maximality : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Nat.card V = n → cycleSystemCount G ≤ cycleSystemCount (bookOn n)

def claim : Prop :=
  (∀ n : ℕ, 3 ≤ n → cycleSystemCount (bookOn n) = (n-1)^(n-3)) ∧
  Conjecture65Maximality

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fan24_lower : 2^276 ≤ cycleSystemCount (fan 24) := by
  have h := Nat.card_le_card_of_injective (fanEmbedding 24) (fanEmbedding 24).injective
  have hcard : Fintype.card (Earlier 24) = 276 := by decide
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, hcard] at h
  exact h

set_option exponentiation.threshold 300 in
private theorem bookValue_lt_fan24 : 48^46 < cycleSystemCount (fan 24) :=
  lt_of_lt_of_le (by decide : 48^46 < 2^276) fan24_lower


/-- A connected counterexample on 49 vertices. -/
private theorem windmill24_beats_book49 :
    (fan 24).Connected ∧ Nat.card (WindVertex 24) = 49 ∧
    cycleSystemCount (bookOn 49) < cycleSystemCount (fan 24) := by
  refine ⟨fan_connected _, fan_vertices _, ?_⟩
  rw [book_count_exact (by decide)]
  exact bookValue_lt_fan24

private theorem maximality_false : ¬ Conjecture65Maximality := by
  intro h
  obtain ⟨_, hv, hlt⟩ := windmill24_beats_book49
  exact (not_le_of_gt hlt) (h 49 (by decide) (WindVertex 24) (fan 24) hv)

theorem result : ¬ claim := fun h => maximality_false h.2

end D5.S3.Combinatorics.Graph.CorryCycleSystems
