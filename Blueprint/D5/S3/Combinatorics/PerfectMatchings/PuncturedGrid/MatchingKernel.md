# Binary incidence kernels for supported bijections

## Abstract

Relative to a reference bijection, changing to alternate endpoints is encoded by vectors in a binary incidence kernel.

**Definition 1.1 (Bijections using the allowed endpoints).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.SupportedBijection`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.SupportedBijection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a reference bijection ref from E to X and an optional alternate endpoint other for each element of E, take the subtype of bijections f from E to X for which each f(e) is ref(e) or is the value present at other(e).

**Definition 1.2 (Binary incidence of the allowed endpoints).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.incidence`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.incidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite E and decidable equality on X, this linear map takes a binary coefficient at each e in E. The output at x in X is the sum of the coefficients at all e for which x is the reference or alternate endpoint.

**Definition 1.3 (Supported bijections correspond to binary kernel vectors).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.supportedBijectionEquivKer`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.supportedBijectionEquivKer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite E and X with decidable equality on X, assume an alternate endpoint, when present, differs from the reference at every e. SupportedBijection ref other is then equivalent to the underlying type of the kernel of incidence ref other. The vector records precisely the labels switched away from the reference.

**Theorem 1.4 (A supported permutation from the binary constant kernel).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.exists_supported_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.exists_supported_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a square matrix over the field with two elements on a finite nonempty index type. Suppose every row has a nonzero entry, the all-ones vector is in the right kernel, and every vector in that kernel is constant. There exists a bijection of the index type to itself that chooses a nonzero entry in every row.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.SupportedBijection`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.exists_supported_equiv`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.incidence`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.supportedBijectionEquivKer`
