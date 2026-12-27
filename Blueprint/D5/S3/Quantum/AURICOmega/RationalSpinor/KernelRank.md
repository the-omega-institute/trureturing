# The rational ranks of the signed and of the projective fidelity

## Abstract

The signed fidelity of rational unit quaternions has rational rank five, and the squared normalized dot product of rational rays of integer quaternions has rational rank ten.

Factors(K, m) says that there are rational functions f and g with K(p, q) equal to the sum of f(p, k) g(q, k) over all k below m, for all points p and q. The least such m is the rank of K over the rational numbers.

The signed fidelity of two rational unit quaternions is signed(p, q) = (1 + p·q)/2. The projective fidelity of two nonzero integer quaternions is projective(a, b) = (a·b)²/(|a|² |b|²). The dot is the Euclidean dot product of the four coordinates.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The signed fidelity has rank five).**

$$\forall m \in \mathbb{N},\; \operatorname{Factors}\left(signed, m\right) \Leftrightarrow 5 \le m$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank.signed_fidelity_rank_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The points are all rational unit quaternions. On a subset of them the rank can be smaller.

This is Omega.KernelRank.signed_factorsThrough_iff.

**Theorem 1.2 (The projective fidelity has rank ten).**

$$\forall m \in \mathbb{N},\; \operatorname{Factors}\left(projective, m\right) \Leftrightarrow 10 \le m$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank.projective_fidelity_rank_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The points are all nonzero integer quaternions, and quaternions on one rational ray have the same fidelities.

This is Omega.KernelRank.projective_factorsThrough_iff.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank.projective_fidelity_rank_ten`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/KernelRank.signed_fidelity_rank_five`
