# Finite orthogonal pinching

## Abstract

The trace norm of a finite orthogonal pinching.

**Theorem 1.1 (Exact block trace norms and collective contraction).**

$$\forall H \in CompleteComplexHilbertSpace, I \in FiniteType, P \in \operatorname{BoundedComplexOperatorFamily}\left(I, H\right), T \in \operatorname{TraceClass}\left(H\right),\; \left(\left(\forall i \in I,\; \operatorname{IsStarProjection}\left(\operatorname{apply}\left(P, i\right)\right)\right) \land \left(\forall i \in I, j \in I,\; i \ne j \Rightarrow \operatorname{apply}\left(P, i\right) \cdot \operatorname{apply}\left(P, j\right) = 0\right)\right) \Rightarrow \left(\left\lVert \sum_{i \in I} {\operatorname{compress}\left(\operatorname{apply}\left(P, i\right), T\right)} \right\rVert_{1} = \sum_{i \in I} {\left\lVert \operatorname{compress}\left(\operatorname{apply}\left(P, i\right), T\right) \right\rVert_{1}} \land \sum_{i \in I} {\left\lVert \operatorname{compress}\left(\operatorname{apply}\left(P, i\right), T\right) \right\rVert_{1}} \le \left\lVert T \right\rVert_{1}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/FinitePinching.norm_sum_compress_eq_and_le` (`✓ std3`). ∎

*Citation.* Watheq Bani-Domi; Fuad Kittaneh; Mutaz Shatnawi (2020). *New norm equalities and inequalities for certain operator matrices*. DOI: [10.7153/mia-2020-23-80](https://doi.org/10.7153/mia-2020-23-80). URL: <https://files.ele-math.com/articles/mia-23-80.pdf>.

*Commentary.*

Let H be a complete complex Hilbert space, I a finite index type, P a family of bounded self-adjoint idempotents with P_i P_j = 0 for distinct indices, and T an arbitrary trace-class operator. The bundled compression has underlying operator X_i = P_i T P_i. Both the norm of the sum of the X_i and each block norm are trace norms. The theorem gives equality between the norm of the sum and the sum of the norms, and bounds their common value by the trace norm of T.

The equality and contraction are classical. The cited direct-sum formula and equation (4), p. 1042, give the two trace-norm relations at p = 1 for finite operator matrices over a common separable Hilbert space. Proposition 2.2(iv) of the partial-pinching reference gives contractivity on symmetrically normed ideals on an infinite-dimensional separable Hilbert space. Its orthogonal projection family is nontrivial and may omit the complementary subspace. See `D5/L/HilbertOperators/chiumiento2013geometry`. The Lean proof below works on any complete complex Hilbert space and covers partial and empty finite projection families.

Take A_i to be the adjoint of the polar factor of X_i. The real trace of A_i X_i gives the trace norm of X_i. Put B_i = P_i A_i P_i and W = sum_i B_i. In W* W the mixed products vanish. Each B_i* B_i is bounded above by P_i, and the sum of the P_i is a projection bounded above by the identity. Thus W has operator norm at most one. Cyclicity and the support of the B_i give the same real trace pairing with W on T and on the sum of the X_i. The pairing equals the sum of the individual trace norms in each case. The trace-pairing bound gives both lower estimates for the two input norms, and the trace-norm triangle inequality gives the reverse estimate for the block sum.

The family can leave a complementary subspace, since the proof only requires the sum of the projections to be bounded by the identity. The finite index type supplies the finite sums and may be empty. Completeness and the complex scalar field are the hypotheses of the trace-class, adjoint and polar-decomposition interfaces used here. Trace-class membership supplies the bundled blocks and the finite trace pairings. For a spectral partition, the projections of its disjoint cells satisfy the hypotheses, so the estimate applies to the unread output and to differences of trace-class inputs.

The following hand calculations are uncompiled examples. On the complex plane with two coordinates, the single projection onto the first coordinate and T equal to that projection attain the constant one with a nonzero complementary subspace. Two copies of the identity on the complex line with T equal to the identity give a block norm sum of two, showing the role of pairwise orthogonality. On the same line P equal to twice the identity gives a block norm of four and shows the role of idempotence. On the complex plane with two coordinates, the idempotent with rows (1, 2) and (0, 0) has trace norm sqrt(5). Taking T equal to the identity gives P T P = P and input trace norm two, showing the role of self-adjointness.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/FinitePinching.norm_sum_compress_eq_and_le`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/FiniteCompression](FiniteCompression.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Pairing](Pairing.md)
