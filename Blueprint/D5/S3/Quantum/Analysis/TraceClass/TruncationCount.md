# A Hilbert-Schmidt bound for truncated modes

## Abstract

Finite orthonormal mode counts from two norm errors.

**Theorem 1.1 (Count from retained norm).**

$$\operatorname{card}\left(I\right) \cdot \operatorname{square}\left(1 - a - b\right) \le \operatorname{tsum}\left(\left(\operatorname{square}\left(\operatorname{norm}\left(P\left(U\left(Q\left(h\left(j\right)\right)\right)\right)\right)\right)\right)_{j \in w}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/TruncationCount.card_mul_sq_retention_le_tsum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be a complete complex Hilbert space and v a finite orthonormal family indexed by I. Let h be a Hilbert basis of H indexed by a set w of vectors in H. Let U, P and Q be bounded complex linear operators on H with norm(U) and norm(P) at most one. Assume nonnegative real a and b with a+b at most one. For each i, assume norm(U(v(i))) equals one, norm(v(i)-Q(v(i))) is at most a, and norm(U(v(i))-P(U(v(i)))) is at most b. Assume that the squares of the norms of P(U(Q(h(j)))) are summable over j in w.

Contractivity propagates the first error through P and U. The triangle inequality then gives retained norm at least 1-a-b for every mode. Squaring and summing over the family bounds the resulting count by a partial sum on an extended Hilbert basis. Basis independence identifies the full square sum on that basis with the given one. In the Cauchy window count the two errors come from input and output frequency truncation.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/TruncationCount.card_mul_sq_retention_le_tsum`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/HilbertSchmidt](HilbertSchmidt.md)
