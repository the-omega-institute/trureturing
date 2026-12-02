# A quadratic one-sided bound in characteristic two

## Abstract

A projective permutation orbit forces quadratic reverse distance in characteristic two.

For finite-dimensional subspaces U and Z, d(U,Z) is dim U minus dim(U ∩ Z). The order of the arguments determines which dimension is lost.

**Theorem 1.1 (The exact orbit and invariant witness).**

Lean statement: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Polishchuk, Jack Ryan (2026). *Almost Invariant Elements in Modular Lattices and Subspaces*. DOI: [10.48550/arXiv.2612.00906](https://doi.org/10.48550/arXiv.2612.00906). URL: <https://arxiv.org/abs/2612.00906v1>.

*Acknowledgement.* Yuri G. Zarhin (2002). *Hyperelliptic Jacobians without complex multiplication, doubly transitive permutation groups and projective representations*. DOI: [10.48550/arXiv.math/0201185](https://doi.org/10.48550/arXiv.math/0201185). URL: <https://arxiv.org/abs/math/0201185v1>.

*Acknowledgement.* B. Mortimer (1980). *The modular permutation representations of the known doubly transitive groups*. DOI: [10.1112/plms/s3-41.1.1](https://doi.org/10.1112/plms/s3-41.1.1). URL: <https://doi.org/10.1112/plms/s3-41.1.1>.

*Commentary.*

For every characteristic-two division ring K and odd prime power q there is a finite group acting by coordinate permutations and a single orbit with at least two distinct members. Each member has dimension q². The directed distance between any ordered pair of distinct members is q. The zero subspace is invariant and has distance zero into each member. Every invariant W with distance at most q into each member has reverse distance exactly q² from each member.

The orbit consists of the spaces of functions on projective points that vanish on a line. Each line has q+1 points, and distinct lines meet in one point. If W contains a nonconstant vector, double transitivity places unequal coordinates in the affine chart. Translation differences and the even sum over the nonzero elements of the quadratic extension produce a coordinate difference in W. Double transitivity supplies all differences. Their restrictions span the functions on a line, forcing distance q+1 into its vanishing space. Thus each permitted W consists of constant vectors and intersects every orbit member trivially.

Zarhin's Lemma 3.16, citing Mortimer's Table 1, gives absolute simplicity of the characteristic-two projective permutation heart over F₂ for PSL and odd field order. The coordinate proof here gives the restriction ranks over characteristic-two division rings.

**Theorem 1.2 (The lower bound for every valid function).**

Lean statement: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_bound_ge_sq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_bound_ge_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Polishchuk, Jack Ryan (2026). *Almost Invariant Elements in Modular Lattices and Subspaces*. DOI: [10.48550/arXiv.2612.00906](https://doi.org/10.48550/arXiv.2612.00906). URL: <https://arxiv.org/abs/2612.00906v1>.

*Acknowledgement.* Yuri G. Zarhin (2002). *Hyperelliptic Jacobians without complex multiplication, doubly transitive permutation groups and projective representations*. DOI: [10.48550/arXiv.math/0201185](https://doi.org/10.48550/arXiv.math/0201185). URL: <https://arxiv.org/abs/math/0201185v1>.

*Acknowledgement.* B. Mortimer (1980). *The modular permutation representations of the known doubly transitive groups*. DOI: [10.1112/plms/s3-41.1.1](https://doi.org/10.1112/plms/s3-41.1.1). URL: <https://doi.org/10.1112/plms/s3-41.1.1>.

*Commentary.*

For a uniform one-sided bound f on finite-group orbits in finite-dimensional spaces over K, f(q) is at least q² for every odd prime power q.

**Theorem 1.3 (No uniform affine-linear bound).**

Lean statement: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_not_affine_linear`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_not_affine_linear` (`✓ std3`). ∎

*Resolves.* `Problems/polishchuk-ryan-2026-characteristic-two` (proved) by `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_not_affine_linear`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"polishchuk-ryan-2026-characteristic-two","declaration_gid":"D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_not_affine_linear","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alexander Polishchuk, Jack Ryan (2026). *Almost Invariant Elements in Modular Lattices and Subspaces*. DOI: [10.48550/arXiv.2612.00906](https://doi.org/10.48550/arXiv.2612.00906). URL: <https://arxiv.org/abs/2612.00906v1>.

*Commentary.*

The odd prime powers 3ⁿ are unbounded. For each pair of natural coefficients a and b, the exact lower bound exceeds aq+b for some q in this family.

## References

- Truth anchor: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_bound_ge_sq`
- Truth anchor: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_lower_bound`
- Truth anchor: `D5/S3/LinearAlgebra/PolishchukRyanCharTwo.charTwo_one_sided_not_affine_linear`
