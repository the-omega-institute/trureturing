# The projective 2-Sidon maximum over the field with thirteen elements

## Abstract

A subset of the field with thirteen elements is projective 2-Sidon exactly when it has at most five elements.

**Definition 1.1 (Projective 2-Sidon sets).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon13.IsProjectiveTwoSidon`

*Formalization.* `D5/S3/Arith/FiniteFields/ProjectiveSidon13.IsProjectiveTwoSidon` (`✓ std3`).

*Citation.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

A subset A of 𝔽₁₃ is projective 2-Sidon if, for every triple (a,b,c) with b² − ac ≠ 0, at most two two-element subsets {u,v} of A satisfy auv + b(u+v) + c = 0. The equation is symmetric and each pair has distinct endpoints. Scaling the triple by a nonzero scalar multiplies the equation by that scalar and the discriminant by its square, so the predicate gives the same condition on projective classes.

**Theorem 1.2 (Exactly the subsets of size at most five).**

Lean statement: `D5/S3/Arith/FiniteFields/ProjectiveSidon13.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FiniteFields/ProjectiveSidon13.result` (`✓ std3`). ∎

*Resolves.* `Problems/nagy-weiner-2026-projective-sidon-order-13` (proved) by `D5/S3/Arith/FiniteFields/ProjectiveSidon13.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nagy-weiner-2026-projective-sidon-order-13","declaration_gid":"D5/S3/Arith/FiniteFields/ProjectiveSidon13.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zoltán Lóránt Nagy and Zsuzsa Weiner (2026). *Extremal secant size distributions in projective planes*. DOI: [10.48550/arXiv.2610.28541](https://doi.org/10.48550/arXiv.2610.28541). URL: <https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4>.

*Commentary.*

The set {0,1,2,3,4} has five elements. Every subset A of 𝔽₁₃ is projective 2-Sidon exactly when |A| ≤ 5. The maximum is therefore five for q = 13 and h = 2 in Nagy and Weiner’s Problem 6.4.

For fixed admissible coefficients and endpoint u, the equation is linear in the partner v. A zero coefficient of v at a solution would also force the constant term to vanish, making b² − ac zero. Thus each endpoint has at most one partner. The solution pairs are disjoint, so three pairs would use six elements.

The property passes to subsets and is preserved by an affine map x ↦ r + dx with d ≠ 0. Substituting the map into the equation multiplies the discriminant by d². Any six-element candidate can therefore be normalized to contain 0 and 1.

For each of the 330 choices of four further residues, the checker tries up to fifteen partitions of the six elements into three pairs. For a pair {u,v}, form the row (uv,u+v,1). The cross product of the first two rows proposes the coefficients. The check verifies a nonzero discriminant and three distinct solution pairs with distinct endpoints in the set. The kernel verifies a successful check for each normalized set. Checker soundness turns each success into an obstruction after normalization, which supplies the upper bound.

## References

- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon13.IsProjectiveTwoSidon`
- Truth anchor: `D5/S3/Arith/FiniteFields/ProjectiveSidon13.result`
- Dependency: [D5/S3/Arith/FiniteFields/ProjectiveSidon](ProjectiveSidon.md)
