# Integer-dilate translation of adjacent block polytopes

## Abstract

Reduced rational capacities characterize interior lattice translation at integer dilates.

**Definition 1.1 (Integer-dilate lattice translation).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.IntegerTranslation`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.IntegerTranslation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For each nonnegative integer n, an integral point x lies in the ambient real interior of (n+c) times the polytope exactly when x minus the integral vector z lies in the actual closed dilation by n. At n equal to zero the closed dilation is the singleton origin.

**Theorem 1.2 (Reduced-capacity translation criterion).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integerTranslation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integerTranslation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a positive block size a and positive rational capacities on active edges, a positive integer c and an integral z give the translation precisely when z is the all-ones vector and c u(e) = 2 a v(e) + 1 at every retained edge, where u(e) and v(e) are the reduced numerator and denominator. At n=0 the translated interior lattice set is a singleton. Positivity implies that if any lattice point is interior at this scale, then the all-ones point is also interior there. Uniqueness therefore forces z to be the all-ones vector. Near a large multiple of a strict edge witness, floor every coordinate and correct one coordinate by a bounded integer. This attains the closed maximum floor(n b(e)) and the interior maximum ceil(n b(e)) minus one at all sufficiently large scales. The translated maxima differ by 2 a. Reducedness lets multiplication by u(e) attain every residue modulo v(e) at arbitrarily large scales. The residues zero and v(e) minus one force the equality. Conversely the strict integral bound with right side n u(e) + 1 is equivalent to the closed bound with right side n u(e).

**Theorem 1.3 (First interior lattice point).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.codegree_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.codegree_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For positive real active capacities and positive block size a, the least positive integer dilation having an interior lattice point is floor(2 a divided by the minimum active capacity) plus one. Here the theorem takes a retained edge of minimum capacity. The retained-edge minimum theorem supplies such an edge. Every positive integral point has at least 2 a at each edge and the all-ones point attains that value.

**Theorem 1.4 (Integral capacity words).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integralCapacity_translation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integralCapacity_translation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For positive integral active capacities and positive block size, a translation exists exactly when all retained capacities have one common positive integer value B dividing 2 a + 1.

**Theorem 1.5 (Translation index equals codegree).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.translation_is_codegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.translation_is_codegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For positive rational capacities on active edges, whenever the integer-dilate translation holds, c is this least positive integer dilation. The all-ones point is its unique interior lattice point.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.IntegerTranslation`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.codegree_eq`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integerTranslation_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integralCapacity_translation_iff`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.translation_is_codegree`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges](RetainedEdges.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein](../AlternatingAdjacentSumGorenstein.md)
