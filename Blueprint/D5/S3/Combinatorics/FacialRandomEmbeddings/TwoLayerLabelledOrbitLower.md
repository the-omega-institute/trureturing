# Arbitrary stochastic rows, no symmetry restriction

## Abstract

Full labelled two-layer Markov lower

**Theorem 1.1 (Exact conditional true-pair hit bound).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_arbitrary_singleton_pair_hit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_arbitrary_singleton_pair_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every stochastic output row on the full finite subset alphabet is allowed. For a fixed true input singleton and all uniformly counted latent subsets containing it, every pair output requires a second distinct label among the latent sites. Exact subset counts and the row budget bound the mean true-pair mass by the without-replacement hit fraction. Nonincident pairs and other outputs are not assumed absent.

**Theorem 1.2 (Literal true-event lower for arbitrary labelled kernels).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_forward_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_forward_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual normalized weighted source kernel is used in the true-pair event at every latent of the fixed size. Its pair input rows have at most their full mass, and singleton rows are summed using the exact conditional hit count; the singleton departure bounds and actual event inequalities force the parametric forward gap against every stochastic full-labelled kernel. No permutation averaging, equivariance or containment assumption enters this lower bound. The companion reverse lower and explicit labelled route mass theorems provide further exact checks in the same module.

**Theorem 1.3 (Reverse arbitrary-label true-event bound).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_reverse_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_reverse_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniformly averaging actual latent sets converts weighted row observables to their global means within each singleton and pair class. The true-singleton event and the full latent true-pair event impose exact row budgets. Their cancellation yields the reverse parametric lower for arbitrary labelled kernels, with no equivariance or containment hypothesis.

**Theorem 1.4 (Literal stochastic labelled routes).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_route_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_route_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The forward route invents a uniformly chosen second label from a singleton, otherwise retaining it; the reverse route retains a pair or returns one of its uniformly chosen constituents. Both are stochastic on the entire labelled subset alphabet.

**Theorem 1.5 (Exact pair row hit fractions).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_route_hits`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_route_hits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a true input singleton, the true-pair hit is exactly the new-label fraction times forward departure probability; reverse output remains singleton. A true input pair has the exact specified retention in both routes.

**Theorem 1.6 (Actual true-pair event masses of the routes).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_event_routes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_event_routes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual weighted labelled observations and the exact row hit counts give the normalized true-pair event mass for both routes at every nonempty latent. The independent written proof evaluates all remaining event deficits and full total variation, selects both finite optima, and establishes the asymptotics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_arbitrary_singleton_pair_hit`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_forward_lower`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_reverse_lower`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_event_routes`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_route_hits`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_route_budget`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerMarkovRisk](TwoLayerMarkovRisk.md)
