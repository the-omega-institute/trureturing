/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFour
   generality: I
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=none
   digest: The finite positive-order feasible graph class and its four-adjacency excess supremum. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

/-! # Feasible excess at adjacency dimension four

The budget bounds the 4-adjacency dimension before adjoining one universal vertex.
The graph class consists of finite simple graphs of positive order for which the
join admits a 4-adjacency generator.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
namespace ExactFour

/-- Eligible excess values in the article's finite, nonempty graph class. -/
def ExcessValues (s : ℕ) : Set ℕ∞ :=
  {e | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (_ : DecidableEq V)
      (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    (∃ T, Generator (joinOne H) 4 T) ∧
    adim H 4 ≤ (s : ℕ∞) ∧
    adim (joinOne H) 4 - adim H 4 = e}

/-- The supremum of feasible excesses at budget `s` in Remark 7.4. -/
noncomputable def E4 (s : ℕ) : ℕ∞ := sSup (ExcessValues s)

end ExactFour
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
