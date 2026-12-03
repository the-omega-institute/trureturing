# Păun’s Partition Converse for Arbitrary Endpoints

## Abstract

Bracketed positivity of the product fails to guarantee compatible intermediate partitions.

**Definition 1.1 (Necessity for Theorem 1.20).**

$$claim \Leftrightarrow \left(\forall t \in \mathbb{N},\; 2 \le t \Rightarrow \left(\forall d \in \operatorname{Fin}\left(t + 1\right)\to \mathbb{N},\; \left(\forall i \in \operatorname{Fin}\left(t + 1\right),\; 0 < d(i)\right) \Rightarrow \left(\forall M \in \operatorname{Factors}\left(d\right),\; \forall R \in \operatorname{Partition}\left(d(0)\right),\; \forall C \in \operatorname{Partition}\left(d(Fin.last(t))\right),\; \left(\forall i \in \operatorname{Fin}\left(t\right),\; \operatorname{RowAllowable}\left(M(i)\right)\right) \Rightarrow \left(\operatorname{BracketedPositive}\left(\operatorname{product}\left(d, M\right), R, C\right) \Rightarrow \operatorname{HasPartitionChain}\left(M, R, C\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.claim` (`✓ std3`).

*Citation.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

The row and column endpoint partitions are given. Each matrix is real, nonnegative and has a positive entry in each row. The factors have adjacent dimensions d(i) and d(i+1). A partition chain covers every index at every position, has the given endpoints and makes each factor bracketed-positive across its adjacent partitions.

**Theorem 1.2 (The general converse is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Udrea Păun (2026). *G⁺ Method and Černý Conjecture*. DOI: [10.48550/arXiv.2611.41266](https://doi.org/10.48550/arXiv.2611.41266). URL: <https://arxiv.org/abs/2611.41266v1>.

*Commentary.*

An entrywise positive product satisfies bracketed positivity between the one-block row partition and the singleton column partition. For any singleton output block, select the full row block and use entrywise positivity on its rows. Thus the general necessity would imply the fixed-endpoint necessity already refuted by the two stochastic factors.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result`
- Dependency: [D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation](PaunFixedEndpointConverseRefutation.md)
