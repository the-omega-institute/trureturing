# Affine spanning and parity collisions in finite mixture channels

## Abstract

When does one hidden class determine which class expectations are identifiable?

Each hidden state i carries a natural-number label and a real observation column Cᵢ. A population is any vector of nonnegative weights with sum one. Its observation is the weighted sum of the columns. The book takes i to be a mask, its label to be its cardinality, and the coordinates to describe the observed count law. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7329883825

Suppose every observed column belongs to the affine hull of the columns of one class r. Let I mean that every two populations with equal observations give equal expectations of the label score f. Let K mean f(label(i))=f(r) for every hidden state i. This condition concerns the realized labels.

**Theorem 1.1 (A single affinely spanning class).**

$$I \iff K$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/AffineClassIdentifiability.spanning_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the signed affine representation of Cᵢ from the point mass at i. The resulting weights have zero total mass and zero observation. Their positive and negative parts have the same mass. If this mass is positive, normalizing gives two ordinary probability laws with the same observation. A zero common mass forces every signed weight to vanish. Identifiability then sets the score at i equal to an affine average of f(r), which is f(r). Conversely every population has the same expectation of a score constant on realized labels.

Mark each state true or false, for example by even versus odd mask cardinality. Assign nonnegative weights with equal positive total mass on the two sides. Suppose their signed observation sum is zero, using a positive sign on the true side. Let R be the least achievable worst absolute error in estimating the probability of the true side for the two populations constructed from these weights.

**Theorem 1.2 (A balanced signed certificate gives exact two-population risk).**

$$R = \frac{1}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/AffineClassIdentifiability.signed_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the restricted weights on the two sides by their common mass. The two observations coincide, and their true-side probabilities are one and zero. Every decoder at the common observation has distance at least one half from one of these two endpoints. The constant estimate one half attains the bound. The two hidden label laws have disjoint parity supports when the mark is parity, so any error bound for the total variation of the full label law also controls this binary event. The source verifies affine-rank and positive-weight certificates for specific finite prefixes using interval arithmetic. The kernel statements here give the implications of such certificates for arbitrary finite channels.

## References

- Truth anchor: `D5/S3/TotalVariation/AffineClassIdentifiability.signed_collision`
- Truth anchor: `D5/S3/TotalVariation/AffineClassIdentifiability.spanning_class`
