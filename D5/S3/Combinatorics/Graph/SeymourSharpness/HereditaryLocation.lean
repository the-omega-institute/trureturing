/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every root reaches a global Seymour vertex within its original outdegree. -/


module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation

/-!
# Locating a Seymour vertex from an arbitrary root

This formalizes Theorem 1.3 and the shrinking-boundary construction of Section 4
of Arpan Sadhukhan and Sagnik Sen, arXiv:2606.30588v2. The authors credit Felix's
argument in a related context and the related construction in Proposition 4 of
Espuny Díaz, Girão, Granet and Kronenberg. This is published mathematics.

Assume every nonempty induced subgraph has a Seymour vertex, with both
neighborhoods computed inside that subgraph. No separate orientation hypothesis
is needed. From every root there is an actual
walk to a Seymour vertex of the full graph, of length at most the root's original
outdegree. The finite carrier is arbitrary, including the empty type.

Start with the singleton root. If a Seymour vertex of the current induced
subgraph is globally bad, adjoining its outside first neighbors strictly reduces
the outgoing boundary. Induced second neighbors inject into global second
neighbors; equality is not needed. Each enlargement increases the available
walk-length bound by one. The sum of that bound and the boundary cardinality
never exceeds the original root's outdegree. Strong induction on the boundary
cardinality terminates this construction, including at empty boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness

open Omega.Combinatorics.Graph.SeymourSharpness

variable {V : Type*}

/-- Sadhukhan–Sen, Theorem 1.3: hereditary induced Seymour existence gives the
original outdegree radius from every root, in the same actual directed graph. -/
theorem hereditary_location [Finite V] (R : V → V → Prop)
    (hereditary : ∀ S : Set V, S.Nonempty →
      ∃ x : S, Good (fun a b : S => R a.1 b.1) x)
    (v : V) :
    ∃ w : V, ∃ k : ℕ, k ≤ outDegree R v ∧ Walk R k v w ∧ Good R w := by
  simpa only [Nat.one_mul] using gap_location R 1 hereditary (by
    intro x hbad
    unfold Good at hbad
    omega) v

end D5.S3.Combinatorics.Graph.SeymourSharpness
