# Sharp hub optimization

## Abstract

The hub core has three loops joined by three distinct spokes. Its length tuple is [a,p,q,r,b,c] in row order, with p,q,r the bridge lengths.

**Theorem 1.1 (Hub quadratic).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The exact table gives a polynomial of the three cycle lengths and the three bridges.

**Theorem 1.2 (Unit bridges and balanced cycles).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For bridges of positive integer length, the hub bound is attained precisely at unit bridges and balanced cycle lengths.

**Theorem 1.3 (Total hub length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_total`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The total length is a+b+c+p+q+r.

**Theorem 1.4 (Large-order bound and equality).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.large_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.large_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For all rows with lengths at least their base and total m≥12, the hub optimum dominates. Equality forces the hub with unit bridges and balanced cycle lengths.

**Theorem 1.5 (A canonical maximizing tuple).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.largeWitness_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.largeWitness_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For every m≥12, the canonical triple with sum m−3 satisfies the base, total and optimum conditions.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_optimum`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_polynomial`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.hub_total`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.largeWitness_spec`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub.large_optimum`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Nonhub](Nonhub.md)
