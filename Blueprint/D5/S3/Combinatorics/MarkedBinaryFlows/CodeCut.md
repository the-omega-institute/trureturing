# The raw four-state cut matrix

## Abstract

Exact rational rank of the two-replica cut matrix of a binary code.

**Theorem 1.1 (Rational rank of the original table).**

$$\begin{aligned}&\forall A\quad \text{a vector space over }\mathbb{F}_{2},\quad \forall C\quad \text{a finite vector space over }\mathbb{F}_{2},\\&\forall L\subseteq A\times C\quad \text{a finite linear subspace },\\&\forall Q:L\times L\to\mathbb{F}_{2}\quad \text{bilinear with }(\forall u,v\in L,Q\left(u, v\right)=Q\left(v, u\right)),\\&L_{A}:=\ker(\operatorname{pr}_{C}|_{L}),\quad L_{C}:=\ker(\operatorname{pr}_{A}|_{L}),\\&\operatorname{cross}\left(L, Q\right):L_{A}\to L_{C}^{*},\quad \forall x\in L_{A},y\in L_{C},\quad \operatorname{cross}\left(L, Q\right)\left(x\right)\left(y\right)=Q\left(x, y\right),\\&\operatorname{sgn}:\mathbb{F}_{2}\to\mathbb{Q},\quad \operatorname{sgn}\left(0\right)=1,\quad \operatorname{sgn}\left(1\right)=-1,\\&\operatorname{rawMatrix}\left(L, Q\right)\in\mathbb{Q}^{A^{2}\times C^{2}},\\&\forall a\in A^{2},\quad c\in C^{2},\\&(p_{1},p_{2}):=((a_{1},c_{1}),(a_{2},c_{2})),\\&\operatorname{rawMatrix}\left(L, Q\right)_{a,c}=\begin{cases}\operatorname{sgn}\left(Q\left(p_{1}, p_{1}\right)+Q\left(p_{2}, p_{2}\right)+Q\left(p_{1}, p_{2}\right)\right)&\text{if }p_{1},p_{2}\in L\\0&\text{otherwise }\end{cases},\\&\operatorname{rank}_{\mathbb{Q}}\left(\operatorname{rawMatrix}\left(L, Q\right)\right) = 4^{\operatorname{dim}_{\mathbb{F}_{2}}\,L - \operatorname{dim}_{\mathbb{F}_{2}}\,L_{A} - \operatorname{dim}_{\mathbb{F}_{2}}\,L_{C} + \operatorname{dim}_{\mathbb{F}_{2}}\,\operatorname{im} \operatorname{cross}\left(L, Q\right)}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernels of the coordinate projections are the two supported subcodes. They intersect trivially, so their dimensions both subtract from the finite code dimension to give the dimension of the common quotient. The left ambient vector space may be infinite. The right ambient space supplies the finite column index. Here the star denotes the binary algebraic dual. A section of the quotient provides the representatives used to decode each block. The row coverage required by the compressed normal form is obtained by composing the existing row encoder with a section of the replica-pairing range.

Finiteness of the code is needed for the dimension subtraction. For the infinite graph of a surjective linear map onto one bit, the left-supported subcode is infinite and the right-supported subcode is trivial. With the zero pairing, the raw table has four nonzero columns of disjoint support. The natural-valued dimensions of the graph and its infinite kernel are both zero, which would give rank one in the displayed formula.

Symmetry cancels the mixed terms within each diagonal evaluation in characteristic two and identifies the reverse cross term with the left-to-right pairing. On the full code with one bit on each side, the nonsymmetric form that multiplies the first argument's right bit by the second argument's left bit has zero left-to-right pairing. Its signed table has four orthogonal rows, so its rank is four while the displayed formula gives one.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/CodeCut.rank_rawMatrix`
- Dependency: [D5/S3/Combinatorics/MarkedBinaryFlows/CutRank](CutRank.md)
