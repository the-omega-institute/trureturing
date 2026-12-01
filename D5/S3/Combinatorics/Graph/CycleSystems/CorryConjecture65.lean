/- GID: D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim; result=D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.result; claim=D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.claim
   digest: The 24-blade triangular windmill beats the 49-vertex book. -/

/-
admission_basis: open-problem-resolution (#37432; Refuted)
Direct frozen dependencies: D5/S3/Combinatorics/Graph/AdjacencyProduct/WindmillClassification.match_1 sha256:aba5bdc251cdded8b0ff634f33ab885e107ac0762a2db1f336e66ae5bf887ee1, D5/S3/Combinatorics/Graph/AdjacencyProduct/WindmillClassification.windmill sha256:f922655f2feec5eba01db0b6f3f5345d1aa0f6306586a51375003f0cdeaf1de0, D5/S3/Combinatorics/Graph/CayleyColoring/CayleyCode.rootedCode sha256:18e70851f6518288d7cb7f55e3bd748e645558b9c9025c15db6e86594406d54d, D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates.Away sha256:74ce6857685b0a88ebdd491aecc5cf10bec9854adfb5cd2156930f6d334f09c3, D5/S3/Combinatorics/Graph/CayleyColoring/TreeDecomposition.Tree sha256:21f7513fffbeabbedb0ce7134057be63e75cbbb1e396508b1086f2db006e0f54
Conjecture65Maximality: proof_shape: content; escape_witness: Conjecture65Maximality; consumers: claim, maximality_false, result.
claim: proof_shape: bind-only; escape_witness: none; consumers: result.
fan24_lower: proof_shape: content; escape_witness: fanEmbedding; consumers: bookValue_lt_fan24.
bookValue_lt_fan24: proof_shape: content; escape_witness: fanEmbedding; consumers: windmill24_beats_book49.
windmill24_beats_book49: proof_shape: content; escape_witness: fanEmbedding, bookEquivTrees; consumers: maximality_false.
maximality_false: proof_shape: content; escape_witness: fanEmbedding, bookEquivTrees; consumers: result.
result: proof_shape: content; escape_witness: fanEmbedding, bookEquivTrees; consumers: settling result.
-/

import D5.S3.Combinatorics.Graph.CycleSystems.BookTrees
import D5.S3.Combinatorics.Graph.CycleSystems.Windmill
import Batteries.Tactic.OpenPrivate

/-! Corry et al., arXiv:2509.11460v1, Conjecture 6.5.

The public result is the designated refutation result (`basis=refutes`) and is exempt from four-slot escape registration (CLAUDE.md §3.9).
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private fan fan_connected fan_vertices Earlier fanEmbedding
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
    (fan 24).Connected ∧ Nat.card (Option (Fin 24 × Fin 2)) = 49 ∧
    cycleSystemCount (bookOn 49) < cycleSystemCount (fan 24) := by
  refine ⟨fan_connected _, fan_vertices _, ?_⟩
  rw [book_count_exact (by decide)]
  exact bookValue_lt_fan24

private theorem maximality_false : ¬ Conjecture65Maximality := by
  intro h
  obtain ⟨_, hv, hlt⟩ := windmill24_beats_book49
  exact (not_le_of_gt hlt) (h 49 (by decide) (Option (Fin 24 × Fin 2)) (fan 24) hv)

theorem result : ¬ claim := fun h => maximality_false h.2

end D5.S3.Combinatorics.Graph.CorryCycleSystems
