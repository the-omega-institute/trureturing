# The affine projective 2-Sidon maximum over the field with seventeen elements

## Abstract

The largest affine projective 2-Sidon sets over the field with seventeen elements have size six.

**Definition 1.1 (Projective 2-Sidon sets).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon17.IsProjectiveTwoSidon`

*Formalization.* `D5/S3/Arith/FiniteFields/ProjectiveSidon17.IsProjectiveTwoSidon` (`✓ std3`).

*Citation.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

A subset A of 𝔽₁₇ is projective 2-Sidon if, for every triple (a,b,c) with b² − ac ≠ 0, at most two two-element subsets {u,v} of A satisfy auv + b(u+v) + c = 0. Scaling the triple by a nonzero scalar multiplies the equation by that scalar and the discriminant by its square, so the condition depends only on the projective class.

**Theorem 1.2 (The exact affine maximum is six).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon17.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/ProjectiveSidon17.result` (`✓ std3`). ∎

*Resolves.* `Problems/nagy-weiner-2026-projective-sidon-order-17` (proved) by `D5/S3/Arith/FiniteFields/ProjectiveSidon17.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nagy-weiner-2026-projective-sidon-order-17","declaration_gid":"D5/S3/Arith/FiniteFields/ProjectiveSidon17.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

The set {0,1,4,8,11,16} has six elements and is projective 2-Sidon. Every affine projective 2-Sidon set in 𝔽₁₇ has at most six elements. This gives the affine maximum for q = 17 and h = 2 in Nagy and Weiner’s Problem 6.4.

For the lower bound, scale every admissible triple to (0,1,c) or (1,b,c). The kernel checks the pair bound on the displayed set for all admissible triples in those two families.

The property passes to subsets and is preserved by an affine map x ↦ r + dx with d ≠ 0. Substitution into the equation multiplies the discriminant by d², so any seven-element candidate can be normalized to contain 0 and 1.

For each of the 3,003 normalized seven-element sets, the checker examines its six-element subsets for a partition into three pairs. The cross product of the first two rows (uv,u+v,1) proposes coefficients. The checker verifies the nonzero discriminant and three distinct solution pairs in the set. The kernel verifies success for every normalized set, which rules out all seven-element candidates.

The general maximum distance separable (MDS) bound for an arc in the projective plane over an odd field of order q is q + 1. Here the extra condition bounds how many conic secants can pass through a point off the conic. The exact value six uses that condition.

Cardinality six alone is insufficient. In {0,1,2,3,4,5}, the pairs {0,5}, {1,4}, and {2,3} all solve u + v = 5, whose coefficient triple (0,1,12) has discriminant 1.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon17.IsProjectiveTwoSidon`
- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon17.result`
- Dependency: [D5/S3/Arith/FiniteFields/ProjectiveSidon](ProjectiveSidon.md)
