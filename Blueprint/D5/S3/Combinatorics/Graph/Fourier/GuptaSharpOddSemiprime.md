# Sharp cyclic labelings at distinct odd semiprime orders

## Abstract

Sharp cyclic labelings at distinct odd semiprime orders

**Theorem 1.1 (Classification by twisted differences).**

$$\forall V \in \mathrm{Type}\left(u\right),\; \forall p \in Nat,\; \forall q \in Nat,\; (\mathrm{Prime}\left(p\right) \land \left(\mathrm{Prime}\left(q\right) \land \left(\mathrm{Odd}\left(p\right) \land \left(\mathrm{Odd}\left(q\right) \land p \ne q\right)\right)\right)) \Rightarrow \left(\forall G \in \mathrm{SimpleGraph}\left(V\right),\; \forall label \in \mathrm{Equiv}\left(\mathrm{ZMod}\left((p \cdot q)\right), V\right),\; (\exists x \in V,\; \exists y \in V,\; \mathrm{Adj}\left(G, x, y\right)) \Rightarrow (\mathrm{Sharp}\left(\mathrm{comap}\left(G, label\right)\right) \Leftrightarrow (\exists a \in \mathrm{Units}\left(\mathrm{ZMod}\left((p \cdot q)\right)\right),\; \exists S \in \mathrm{Set}\left(\mathrm{ZMod}\left((p \cdot q)\right)\right),\; a^{2} = 1 \land \left(\mathrm{Nonempty}\left(S\right) \land \left(\mathrm{image}\left((fun (z:\mathrm{ZMod}\left((p \cdot q)\right)) \mapsto -\mathrm{val}\left(a\right) \cdot z), S\right) = S \land \left(\mathrm{Disjoint}\left(S, \mathrm{range}\left((fun (x:\mathrm{ZMod}\left((p \cdot q)\right)) \mapsto (1 - \mathrm{val}\left(a\right)) \cdot x)\right)\right) \land (\forall x \in \mathrm{ZMod}\left((p \cdot q)\right),\; \forall y \in \mathrm{ZMod}\left((p \cdot q)\right),\; \mathrm{Adj}\left(G, \mathrm{label}\left(x\right), \mathrm{label}\left(y\right)\right) \Leftrightarrow \mathrm{Mem}\left(y - \mathrm{val}\left(a\right) \cdot x, S\right))\right)\right)\right)))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.sharp_iff_twisted_difference` (`✓ std3`). ∎

*Resolves.* `Problems/gupta-ferguson-2026-sharp-distinct-odd-semiprime-labelings` (proved) by `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.sharp_iff_twisted_difference`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gupta-ferguson-2026-sharp-distinct-odd-semiprime-labelings","declaration_gid":"D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.sharp_iff_twisted_difference","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Gupta et al., Additive energy and Fourier complexity of graphs, arXiv:2610.31807v1, Question 12.1 asks for a structural replacement for the Boolean constraints of Section 4, including the clause ‘at orders with several distinct prime divisors’. This equivalence covers every order pq for distinct odd primes p and q, every vertex type V, every simple graph G with an edge and every fixed bijection from ZMod (pq) to V. Sharp is Definition 3.12 applied to the pullback of G along that bijection. Disconnected graphs, singular adjacency matrices and zero Fourier columns are allowed.

Theorem 3.15 and the Fourier normal form of Theorem 4.1 reduce sharpness to column sparsity of the Hermitian Fourier adjacency B = F A F*, where A is the rational zero-one matrix in the fixed labels and F has negative character exponent. The two square-root normalizations combine to 1/N, giving B(i,j) as the sum over x,y of A(x,y) times the character at jy−ix, divided by N. Negating the column frequency recovers the paper's F A F. An edge and nonnegative entries give a nonzero coefficient at (0,0). The support involution is unit-equivariant as in Proposition 4.5 and extends by the identity to empty columns.

Under the Chinese remainder isomorphism there are four unit orbits, according to which coordinates are nonzero. Each active orbit carries one sign on each nonzero coordinate, because the involution is equivariant and squares to the identity. On the zero diagonal x = y, grouping the inverse Fourier expansion by the frequency difference τ(j)−j makes each fiber sum vanish. Negatively signed coordinates multiply by −2 in that difference. If the mixed orbit has signs (−,−), its mixed diagonal frequencies have singleton active fibers, which excludes that case. With mixed signs (+,−), a negative first-axis sign also has singleton active fibers. The other asymmetric case follows by swapping the primes. With no active mixed orbit or with signs (+,+), the diagonal excludes negative signs on either active axis.

For mixed signs (+,−) the remaining support is compatible with (1,−1), except for possible positive second-axis frequencies. Its normalized inverse transform, after taking real parts, has the form F(d,s)+H(t). Here d is the first-coordinate difference, while s and t are the second-coordinate sum and difference. For fixed d every pair (s,t) occurs because 2 is invertible. Two nonconstant functions of independent variables would give at least three distinct sums, by choosing two ordered values of each function. The adjacency takes only 0 and 1. If any F(d,·) varies, H is constant and the matrix depends only on the twisted difference for (1,−1). If all such slices of F are constant, it depends only on the ordinary difference. Swapping the prime coordinates handles the other mixed sign.

Take S to be the first-row support, the labels z adjacent to label 0. The edge hypothesis makes it nonempty. Symmetry gives S = −aS, and irreflexivity excludes every diagonal difference (1−a)x from S. Conversely the displayed adjacency criterion gives A(x,y) = A(0,y−ax). Substituting t = y−ax in the Fourier sum leaves a factor that sums the character at (aj−i)x over x. Orthogonality kills that factor when i ≠ aj. Therefore each column has at most one nonzero entry and Theorem 3.15 gives sharpness. This proves sufficiency in the form of Proposition 4.7 and necessity throughout the distinct odd semiprime branch.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.sharp_iff_twisted_difference`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification](../GuptaSharpTwoPower/Classification.md)
