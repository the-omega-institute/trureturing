# Countable localized mixed Gram sums

## Abstract

Trace-norm convergence and finite-subset error for matched output slices.

**Theorem 1.1 (Strong output resolution and trace-norm tails).**

$$\forall H \in CompleteComplexHilbertSpace, I \in CountableType, b \in \operatorname{HilbertBasis}\left(H\right), R \in \operatorname{BoundedComplexOperator}\left(H\right), S \in \operatorname{BoundedComplexOperator}\left(H\right), Q \in \operatorname{Family}\left(I, \operatorname{BoundedComplexOperator}\left(H\right)\right), c \in \operatorname{Family}\left(I, Real\right),\; \left(\left(\forall j \in I,\; \operatorname{c}\left(j\right) = \operatorname{HSNorm}\left(b, \operatorname{Q}\left(j\right) \cdot R\right) \cdot \operatorname{HSNorm}\left(b, \operatorname{Q}\left(j\right) \cdot S\right)\right) \land \left(\left(\forall j \in I,\; \operatorname{IsStarProjection}\left(\operatorname{Q}\left(j\right)\right) \land \left(\operatorname{IsHilbertSchmidt}\left(\operatorname{Q}\left(j\right) \cdot R\right) \land \operatorname{IsHilbertSchmidt}\left(\operatorname{Q}\left(j\right) \cdot S\right)\right)\right) \land \left(\left(\forall x \in H,\; \operatorname{HasSum}\left(\operatorname{QAt}\left(Q, x\right), x\right)\right) \land \operatorname{Summable}\left(c\right)\right)\right)\right) \Rightarrow \left(\exists L \in \operatorname{Family}\left(I, \operatorname{TraceClass}\left(H\right)\right),\; \left(\forall j \in I,\; \operatorname{underlying}\left(\operatorname{L}\left(j\right)\right) = \operatorname{adjoint}\left(\operatorname{Q}\left(j\right) \cdot R\right) \cdot \operatorname{Q}\left(j\right) \cdot S\right) \land \left(\exists hT \in \operatorname{IsTraceClass}\left(\operatorname{adjoint}\left(R\right) \cdot S\right),\; \operatorname{HasSum}\left(L, \operatorname{ofOperator}\left(\operatorname{adjoint}\left(R\right) \cdot S, hT\right)\right) \land \left(\forall F \in \operatorname{Finset}\left(I\right),\; \left\lVert \operatorname{ofOperator}\left(\operatorname{adjoint}\left(R\right) \cdot S, hT\right) - \operatorname{finiteSum}\left(L, F\right) \right\rVert \le \operatorname{omittedSum}\left(c, F\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/LocalizedCrossGram.hasSum_localized_cross_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R and S be bounded endomorphisms of a complete complex Hilbert space, and let Q_j be self-adjoint idempotents whose unconditional sum acts as the identity on every vector. In a common Hilbert basis, write c_j for the product of the Hilbert–Schmidt norms of Q_j R and Q_j S. Assume both localized factors are Hilbert–Schmidt on each slice and that the c_j are summable. The theorem bundles the matched products (Q_j R)* (Q_j S) as trace-class operators, proves their unconditional trace-norm sum is R* S, and bounds the trace-norm error at each finite subset F by the sum of c_j over its complement. The empty subset gives a bound for the whole product.

The classical two-factor Schatten inequality bounds each local product. Completeness gives a limit of the series in the trace norm. Passing to pointwise evaluation is continuous by operator-norm domination. The identity (Q_j R)* (Q_j S) = R* Q_j S then identifies the pointwise sum with R* S by the strong resolution. Pairwise orthogonality is used in the Book to establish that resolution for the disjoint slices. The Lean theorem takes the strong resolution as an input.

In the physical proof of Appendix H, use the residual R and the corresponding model crossing S = C̃₊ or C̃₋ and let Q_j act by multiplication by the indicator of [j,j+1) on the exterior output chart. The paper proves summability of the localized residual norms and a uniform bound on the localized model norms, so their products are summable. The same paper step applies to the other mixed term by taking the adjoint. The kernel estimates and the physical width comparison are outside this Lean statement. [Book consumer](https://github.com/the-omega-institute/trureturing-books/issues/9957) · [Formalization scope](https://github.com/the-omega-institute/trureturing/issues/43389).

The paper reduction for R,S : H → K extends each to the off-diagonal corner of H ⊕ K that sends (x,y) to (0,Rx) or (0,Sx). Extend the output resolution by the identity on H at one slice, or add the projection onto H as one extra slice with zero localized factors. The products are then the original products on H, extended by zero on K. The trace norms and localized Hilbert–Schmidt norms agree by the orthonormal basis formed from the two summands. This corner reduction is a paper argument.

A paper example on ℓ²(ℕ) uses coordinate projections and diagonal R and S. Give R the entry 1 on even indices and 2^(−j−1) on odd indices, and interchange the assignments for S. Each factor has infinitely many entries equal to 1 and is outside the global Hilbert–Schmidt class. The product of the two local norms at j is 2^(−j−1), with total 1.

The classical global product estimate is credited as a prerequisite. [Melrose, Hilbert–Schmidt, trace and Schatten ideals](https://math.mit.edu/~rbm/18.102Sp20/Chapter3.pdf) · [Bell, trace class and Hilbert–Schmidt operators, Theorem 18](https://jordanbell.info/LaTeX/mathematics/traceclass/).

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/LocalizedCrossGram.hasSum_localized_cross_gram`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Banach](Banach.md)
