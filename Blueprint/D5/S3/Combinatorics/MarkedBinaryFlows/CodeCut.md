# The raw four-state cut matrix

## Abstract

Exact rational rank of the two-replica cut matrix of a binary code.

**Theorem 1.1 (Rational rank of the original table).**

$$\begin{aligned}&\forall A,C\quad \text{finite vector spaces over }\mathbb{F}_{2},\\&\forall L\subseteq A\times C\quad \text{linear subspace },\\&\forall Q:L\times L\to\mathbb{F}_{2}\quad \text{bilinear with }(\forall u,v\in L,Q\left(u, v\right)=Q\left(v, u\right)),\\&L_{A}:=\ker(\operatorname{pr}_{C}|_{L}),\quad L_{C}:=\ker(\operatorname{pr}_{A}|_{L}),\\&\operatorname{cross}\left(L, Q\right):L_{A}\to L_{C}^{*},\quad u\mapsto (v\mapsto Q\left(u, v\right)),\\&\operatorname{sgn}:\mathbb{F}_{2}\to\mathbb{Q},\quad \operatorname{sgn}\left(0\right)=1,\quad \operatorname{sgn}\left(1\right)=-1,\\&\operatorname{rawMatrix}\left(L, Q\right)\in\mathbb{Q}^{A^{2}\times C^{2}},\\&\text{entries for }a\in A^{2},\quad c\in C^{2},\quad p_{i}:=(a_{i},c_{i})\quad (i=1,2),\\&\operatorname{rawMatrix}\left(L, Q\right)_{a,c}=\begin{cases}\operatorname{sgn}\left(Q\left(p_{1}, p_{1}\right)+Q\left(p_{2}, p_{2}\right)+Q\left(p_{1}, p_{2}\right)\right)&\text{if }p_{1},p_{2}\in L\\0&\text{otherwise }\end{cases},\\&\operatorname{rank}_{\mathbb{Q}}\left(\operatorname{rawMatrix}\left(L, Q\right)\right) = 4^{\operatorname{dim}_{\mathbb{F}_{2}}\,L - \operatorname{dim}_{\mathbb{F}_{2}}\,L_{A} - \operatorname{dim}_{\mathbb{F}_{2}}\,L_{C} + \operatorname{dim}_{\mathbb{F}_{2}}\,\operatorname{im} \operatorname{cross}\left(L, Q\right)}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernels of the coordinate projections are the two supported subcodes. They intersect trivially, so their dimensions both subtract from the code dimension in the dimension of the common quotient. Here the star denotes the binary algebraic dual. A section of the quotient provides the representatives used to decode each block.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix`
- Dependency: [D5/S3/Combinatorics/MarkedBinaryFlows/CutRank](CutRank.md)
