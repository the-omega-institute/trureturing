/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/HereditaryLocation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every root reaches a global Seymour vertex within its original outdegree. -/

module

public import OmegaMath.Combinatorics.Graph.SeymourSharpness.HereditaryLocation

/-! Publication of Sadhukhan–Sen Theorem 1.3, proved by the library's Section 4 construction. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness

open Omega.Combinatorics.Graph.SeymourSharpness

/-- Every root has an actual bounded walk to a Seymour vertex of the full graph. -/
theorem hereditary_location {V : Type*} [Finite V] (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → ¬ R y x)
    (hereditary : ∀ S : Set V, S.Nonempty →
      ∃ x : S, Good (fun a b : S => R a.1 b.1) x)
    (v : V) :
    ∃ w : V, ∃ k : ℕ, k ≤ outDegree R v ∧ Walk R k v w ∧ Good R w :=
  Omega.Combinatorics.Graph.SeymourSharpness.hereditary_location R hR hereditary v

end D5.S3.Combinatorics.Graph.SeymourSharpness
