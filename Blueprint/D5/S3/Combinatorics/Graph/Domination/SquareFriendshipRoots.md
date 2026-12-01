# Domination roots of square friendship graphs

## Abstract

The square friendship graphs have an exact domination polynomial, only the real root zero for odd petal counts, and an explicit bound on every complex root.

**Definition 1.1 (Vertices of the square flower).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Vertex` (`✓ std3`).

*Citation.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For n petals, the vertices are Option (Fin n × Fin 3), with none representing the common hub. Each petal contributes three distinct non-hub vertices.

**Definition 1.2 (The common-vertex square graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship` (`✓ std3`).

*Citation.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

Section 2 and Figure 2 of arXiv:1501.05856v1 specify n copies of the four-cycle meeting at one vertex. In each petal i the edges in cyclic order are hub–(i,0)–(i,1)–(i,2)–hub. The adjacency is symmetric and loopless, and distinct petals have no edge between their non-hub vertices.

**Definition 1.3 (Closed-neighborhood domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Dominates`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Dominates` (`✓ std3`).

*Citation.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

A finite vertex subset dominates if every vertex equals a selected vertex or is adjacent to a selected vertex.

**Definition 1.4 (Family of dominating subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominatingSets`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominatingSets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

Filter the finite family of all vertex subsets by closed-neighborhood domination.

**Definition 1.5 (Ordinary domination polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominationPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominationPolynomial` (`✓ std3`).

*Citation.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For a finite simple graph and a commutative coefficient ring, sum X raised to the cardinality of S over all vertex subsets S meeting every closed neighborhood. The finite family is dominatingSets of the graph.

**Definition 1.6 (Local quadratic factor).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.A`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.A` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

Over a commutative ring the quadratic A(x) is x² + 3x + 3.

**Theorem 1.7 (Exact weighted enumeration).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For every natural n and every commutative coefficient ring, the domination polynomial is Xⁿ[X A(X)ⁿ + (A(X) − 2)ⁿ − 1]. A subset is determined by its hub bit and its restrictions to the petals. When the hub is selected, the allowable restriction on each petal is any nonempty subset, of weight X A(X). When the hub is omitted, the local path requires its middle vertex or both endpoints, of weight X(A(X) − 2). The one product choice using only middle vertices leaves the hub undominated and contributes the subtracted Xⁿ. Theorem 4 of the source gives a recurrence for the same polynomial. At n = 0 the isolated hub gives X.

**Theorem 1.8 (Total number of dominating subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_dominationCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_dominationCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For every natural n the finite family dominatingSets has cardinality 7ⁿ + 5ⁿ − 1. The hub-selected product has seven choices per petal and the hub-omitted product has five, with its all-middle choice excluded.

**Theorem 1.9 (Conjecture 1 for every odd petal count).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.odd_real_root_iff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.odd_real_root_iff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For every odd natural n and every real x, evaluating the graph's domination polynomial gives zero exactly when x = 0. The quadratic A is strictly positive. For x ≤ −1 the odd power of A(x) − 2 is strictly less than the odd power of A(x). For −1 < x < 0 it is less than 1. In both cases the bracket in the closed form is strictly negative. For positive x the bracket is strictly positive. Odd n is positive, so Xⁿ gives the zero at x = 0.

**Theorem 1.10 (Uniform finite bound for Question 2).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.complex_root_modulus_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.complex_root_modulus_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Somayeh Jahari and Saeid Alikhani (2015). *Domination polynomial of generalized friendship and generalized book graphs*. DOI: [10.48550/arXiv.1501.05856](https://doi.org/10.48550/arXiv.1501.05856). URL: <https://arxiv.org/abs/1501.05856v1>.

*Commentary.*

For every natural n, complex root z, and real t > 0, its modulus r is at most max{8, 1 + exp(t), (3 + sqrt(21 + 8n/t))/2}. At a nonzero root with A(z) nonzero, division by A(z)ⁿ first gives r ≤ exp(2n/|A(z)|) + |A(z)|⁻ⁿ. When r ≥ 8 the quadratic triangle inequality gives |A(z)| ≥ r² − 3r − 3 ≥ 1, yielding (r² − 3r − 3) log(r − 1) ≤ 2n. Comparing the two terms controlled by t proves the uniform bound. The source note gives the sharp asymptotic for the largest modulus in a separate analytic proof, with the matching root supplied by Rouché's theorem.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.A`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Dominates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.complex_root_modulus_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominatingSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.dominationPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.odd_real_root_iff_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_dominationCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.squareFriendship_polynomial`
