# Continuity of geometric distance centers

## Abstract

Hausdorff transport for geometric distance centers.

Jastrzębski and Marchwicki use the Hausdorff metric on nonempty compact sets in §8.5. Theorem 8.12(a) proves upper semicontinuity for the whole family. Part (b) gives continuity at trivial centers, and parts (c)–(d) classify the middle interval. Problem 10.4 asks for the remaining range. The paper cites Bartoszewicz, Filipczak, Horbaczewska, Lindner and Prus-Wiśniowski, Theorem 3.7, on discontinuity at nontrivial centers in the space of all compact sets. The geometric family has its own continuity points. https://arxiv.org/html/2612.09143v1#S8.Thmtheorem12 https://arxiv.org/html/2612.09143v1#S10.Thmtheorem4 https://doi.org/10.12775/tmna.2023.023

**Theorem 1.1 (Hausdorff Lipschitz estimate for the compact missing sums).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.missingCompact_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.missingCompact_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

For 0 < p,q ≤ 1/3 the Hausdorff distance between the missing odd-gap sums is at most (9/4)|p−q|. The recursion is Lemma 8.3 in the paper's even-gap units, with K(q)=qM_q. Compactness attains nearest points. Match the same affine branch or match points of the connecting interval by clamping to its new endpoints. The resulting two-sided estimate is H ≤ H/9 + 2|p−q|, where H is the original Hausdorff distance. https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3

**Theorem 1.2 (Hausdorff Lipschitz estimate through one quarter).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.normalized_quarter_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.normalized_quarter_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

For 0 < p,q ≤ 1/4, the normalized distance centers are within 5|p−q| in the Hausdorff metric. The quarter-range formula matches zero, each discrete index and its limit q, the interval [q,1/2−q], and the translated and dilated compact missing sums. Every scale power is uniformly Lipschitz on this range, so the bound is independent of the scale index.

**Theorem 1.3 (Continuity in literal and normalized units).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.literal_continuousAt_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.literal_continuousAt_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

For every 0 < q < 1/2, the literal and normalized center maps are continuous at the same parameters. Fact 2.1 scales distances by q/(1−q), the hull length of the one-based series. Multiplication by a continuous scalar acts continuously on nonempty compact sets, and the reciprocal is continuous on the same parameter domain. https://arxiv.org/html/2612.09143v1#S2.Thmtheorem1

**Theorem 1.4 (Continuity inside the quarter and high ranges).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.continuousAt_of_lt_quarter_or_high`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.continuousAt_of_lt_quarter_or_high` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

Both center maps are Hausdorff continuous at q if 0 < q < 1/4 or 47/100 < q < 1/2. A neighborhood in the first range carries the uniform Lipschitz bound. In the second range the centers are locally the singleton {0}, by the high-ratio exclusion theorem.

**Theorem 1.5 (Transverse crossing of the missing-sum boundary).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_boundary_approachable`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_boundary_approachable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

For 0 < q < 1/3, a candidate coordinate s=4−1/q−2q^(n+1) on the real boundary of K(q) is approached by parameters where s lies in an odd-gap sum. Positive odd-gap sums approach the boundary even at zero. Transport each of the two summands at its fixed relative position in its addressed odd gap. The sum moves at speed at most 3 in the parameter, while s increases at speed at least 5. The intermediate value theorem yields a crossing arbitrarily close to q.

**Theorem 1.6 (Discontinuity at every discrete boundary hit).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.not_continuousAt_of_candidate_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.not_continuousAt_of_candidate_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

A boundary hit makes the full center discontinuous in both units. The candidate q−q^(n+2) belongs to the center at the hit. Nearby parameters where its coordinate is a positive odd-gap sum lose that candidate. Its neighboring indices are separated by positive gaps. The scaled bands lie below q²/2 and the upper slice starts at q, so neither can supply an approximation to the lost point. This proves the discontinuity direction of the criterion in Problem 10.4.

**Theorem 1.7 (Persistence of a discrete distance).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_persists_of_strict_or_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_persists_of_strict_or_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

For 0 < q < 1/3, a candidate with strictly negative missing-sum coordinate remains below the central cutoff. A candidate coordinate in the interior of K also persists. If nearby coordinates were positive odd-gap sums, the moving gap witnesses could be transported back into a fixed interior ball, contradicting the definition of K. Together with boundary transversality this handles every present discrete distance below q.

**Theorem 1.8 (Recovery at a cutoff accumulated from above).**

Lean statement: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.upper_cutoff_recovered_of_accumulation`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.upper_cutoff_recovered_of_accumulation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Piotr Jastrzębski and Jacek Marchwicki (2026). *Center of distances of geometric Cantorvals*. URL: <https://arxiv.org/abs/2612.09143v1>.

*Commentary.*

Set a=4−1/q. If a lies in the real closure of K(q)∩(a,∞), the distance q can be approximated at all sufficiently close parameters. First choose a strictly surviving missing-sum coordinate as close to a as needed, then transport it using the Hausdorff estimate for K. The strict separation from the moving cutoff keeps the transported distance in the upper slice.

## References

- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_boundary_approachable`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.candidate_persists_of_strict_or_interior`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.continuousAt_of_lt_quarter_or_high`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.literal_continuousAt_iff`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.missingCompact_lipschitz`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.normalized_quarter_lipschitz`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.not_continuousAt_of_candidate_boundary`
- Truth anchor: `D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.upper_cutoff_recovered_of_accumulation`
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance](../AdjointCantorvalDistance.md)
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/Classification](Classification.md)
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/HighRatio](HighRatio.md)
- Dependency: [D5/S3/Topology/Measures/AdjointCantorvalDistance/Intersection](Intersection.md)
