# The six-class support graph

## Abstract

Four maximal independent sets, their polynomial and a specified induced claw in the six-class support graph.

The support graph is defined by Ma and Zhang, Strict log-concavity for Rather’s three-prime zero-divisor problem and three-field products, section 1. The maximal independent sets are given by the independent domination corollary in section 4. Rather gives the prime-triple support decomposition in Theorem 4.1 of arXiv:2606.04789v1, printed pages 18–20. https://doi.org/10.5281/zenodo.24647405

**Definition 1.1 (Six tagged vertex classes).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \operatorname{Vertex}\left(a, b, c\right): \mathit{Type}$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The singleton classes have sizes a, b and c. The two-coordinate classes missing coordinates 1, 2 and 3 have sizes bc, ac and ab. A vertex consists of its class tag and a finite index within that class.

**Definition 1.2 (The graph H(a,b,c)).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \operatorname{H}\left(a, b, c\right): \operatorname{SimpleGraph}\left(\operatorname{Vertex}\left(a, b, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.H` (`✓ std3`).

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

Two singleton vertices are adjacent when their tags differ. A two-coordinate vertex is adjacent exactly to the singleton vertices indexed by its missing coordinate.

**Definition 1.3 (Support of a vertex).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \forall u \in \operatorname{Vertex}\left(a, b, c\right),\; \operatorname{support}\left(u\right): \operatorname{Finset}\left(\operatorname{Fin}\left(3\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.support` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The singleton tag gives the occupied coordinate. The two-coordinate tag gives the omitted coordinate.

**Theorem 1.4 (Adjacency by disjointness).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \forall u \in \operatorname{Vertex}\left(a, b, c\right),\; \forall v \in \operatorname{Vertex}\left(a, b, c\right),\; \operatorname{Adj}\left(\operatorname{H}\left(a, b, c\right), u, v\right) \Leftrightarrow \operatorname{Disjoint}\left(\operatorname{support}\left(u\right), \operatorname{support}\left(v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.adj_iff_disjoint` (`✓ std3`). ∎

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

Number the source coordinates 1, 2 and 3 as Lean indices 0, 1 and 2. Edges join vertices with disjoint supports.

**Definition 1.5 (The two-coordinate set).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \operatorname{pairVertices}\left(a, b, c\right): \operatorname{Set}\left(\operatorname{Vertex}\left(a, b, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.pairVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take every vertex with a two-coordinate support.

**Definition 1.6 (A full coordinate star).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \forall i \in \operatorname{Fin}\left(3\right),\; \operatorname{starVertices}\left(a, b, c, i\right): \operatorname{Set}\left(\operatorname{Vertex}\left(a, b, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.starVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a fixed coordinate, take every vertex whose support contains it.

**Theorem 1.7 (Classification of maximal independent sets).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \left(0 < a \land \left(0 < b \land 0 < c\right)\right) \Rightarrow \left(\forall T \in \operatorname{Set}\left(\operatorname{Vertex}\left(a, b, c\right)\right),\; \operatorname{MaximalIndependent}\left(\operatorname{H}\left(a, b, c\right), T\right) \Leftrightarrow \left(T = \operatorname{pairVertices}\left(a, b, c\right) \lor \left(\exists i \in \operatorname{Fin}\left(3\right),\; T = \operatorname{starVertices}\left(a, b, c, i\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.maximal_independent_iff` (`✓ std3`). ∎

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

The two-coordinate classes form an independent set. A singleton on coordinate i has a neighbor in the two-coordinate class that omits i. An independent set containing a singleton lies in that singleton’s coordinate star, and the same singleton is adjacent to every vertex outside the star. Maximality therefore fills the corresponding set.

**Definition 1.8 (Exactly four maximal independent sets).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \left(0 < a \land \left(0 < b \land 0 < c\right)\right) \Rightarrow \operatorname{Option}\left(\operatorname{Fin}\left(3\right)\right) \equiv \operatorname{MaximalIndependentSets}\left(\operatorname{H}\left(a, b, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.maximalIndependentSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty option selects the two-coordinate set. Each coordinate selects its full star. The singleton classes are nonempty and distinguish these four sets even when some class sizes agree.

**Definition 1.9 (Independent domination polynomial).**

$$\forall V \in \mathit{Type},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Finite}\left(V\right)] \operatorname{independentDominationPolynomial}\left(G\right): \operatorname{Polynomial}\left(\mathit{Nat}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.independentDominationPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each independent dominating set contributes a monomial whose exponent is its cardinality. A set is independent and dominating exactly when it is maximal among independent sets.

**Theorem 1.10 (The four monomials).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \left(0 < a \land \left(0 < b \land 0 < c\right)\right) \Rightarrow \operatorname{independentDominationPolynomial}\left(\operatorname{H}\left(a, b, c\right)\right) = X^{a \cdot b + a \cdot c + b \cdot c} + X^{a + a \cdot b + a \cdot c} + X^{b + a \cdot b + b \cdot c} + X^{c + a \cdot c + b \cdot c}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.independent_domination_polynomial` (`✓ std3`). ∎

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

The all-pair set has size ab+ac+bc. The stars have sizes a+ab+ac, b+ab+bc and c+ac+bc. Repeated exponents add their contributions. At (1,1,1) the polynomial is four times the cube of X.

**Theorem 1.11 (The well-covered triple).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \left(1 \le a \land \left(a \le b \land b \le c\right)\right) \Rightarrow \left(\left(\forall T \in \operatorname{Set}\left(\operatorname{Vertex}\left(a, b, c\right)\right),\; \forall U \in \operatorname{Set}\left(\operatorname{Vertex}\left(a, b, c\right)\right),\; \left(\operatorname{MaximalIndependent}\left(\operatorname{H}\left(a, b, c\right), T\right) \land \operatorname{MaximalIndependent}\left(\operatorname{H}\left(a, b, c\right), U\right)\right) \Rightarrow \operatorname{card}\left(T\right) = \operatorname{card}\left(U\right)\right) \Leftrightarrow \left(a = 1 \land \left(b = 1 \land c = 1\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.well_covered_iff` (`✓ std3`). ∎

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

Equality of the sizes of the all-pair set and the first star forces bc=a. For positive ordered weights this requires a=b=c=1. At that triple each of the four sets has size three.

**Definition 1.12 (Weak unimodality through the degree).**

$$\forall D \in \operatorname{Polynomial}\left(\mathit{Nat}\right),\; \operatorname{coeffUnimodal}\left(D\right): \mathit{Prop}$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.coeffUnimodal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficients increase weakly to a mode and decrease weakly from the mode to the degree.

**Definition 1.13 (Weak log-concavity through the degree).**

$$\forall D \in \operatorname{Polynomial}\left(\mathit{Nat}\right),\; \operatorname{coeffWeakLogConcave}\left(D\right): \mathit{Prop}$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.coeffWeakLogConcave` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each interior index the coefficient squared bounds the product of its neighbors. Internal zeros are included.

**Theorem 1.14 (Shape at prime-triple weights).**

$$\forall p \in \mathit{Nat},\; \forall q \in \mathit{Nat},\; \forall r \in \mathit{Nat},\; \left(\operatorname{Prime}\left(p\right) \land \left(\operatorname{Prime}\left(q\right) \land \left(\operatorname{Prime}\left(r\right) \land \left(p < q \land q < r\right)\right)\right)\right) \Rightarrow \left(\left(\neg \operatorname{coeffUnimodal}\left(\operatorname{independentDominationPolynomial}\left(\operatorname{H}\left(p - 1, q - 1, r - 1\right)\right)\right)\right) \land \left(\operatorname{coeffWeakLogConcave}\left(\operatorname{independentDominationPolynomial}\left(\operatorname{H}\left(p - 1, q - 1, r - 1\right)\right)\right) \Leftrightarrow \left(r - 1 + 2 \ne \left(p - 1\right) \cdot \left(q - 1\right) \land \left(p - 1\right) \cdot \left(q - 1\right) + 2 \ne r - 1\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.prime_triple_independent_domination_shape` (`✓ std3`). ∎

*Citation.* Bilal Ahmad Rather (2024). *A note on the Independent domination polynomial of zero divisor graph of rings*. DOI: [10.48550/arXiv.2401.02559](https://doi.org/10.48550/arXiv.2401.02559). URL: <https://arxiv.org/abs/2401.02559v1>.

*Commentary.*

For ordered distinct primes p, q and r, substitute p-1, q-1 and r-1 for a, b and c. There is a zero between the first two supported exponents, and no adjacent exponents are both supported. The only obstruction to weak log-concavity is a supported pair at distance two. The upper exponents differ in absolute value by |c-ab|. A distance of two from the second to the all-pair exponent forces a=1 and c=b+2, which also gives upper exponents at distance two. When the upper exponents coincide, both monomials contribute to that coefficient. This is Rather’s Proposition 2.5 and equation (2.3), with the gap and collision cases included. https://arxiv.org/abs/2401.02559v1

**Definition 1.15 (The support profile of an embedded claw).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \forall e \in \operatorname{GraphEmbedding}\left(\operatorname{starGraph}\left(\operatorname{Fin}\left(4\right), 0\right), \operatorname{H}\left(a, b, c\right)\right),\; \operatorname{clawSupports}\left(e\right): \operatorname{Fin}\left(4\right) \to \operatorname{Finset}\left(\operatorname{Fin}\left(3\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.clawSupports` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the support at each embedded vertex, starting with the center.

**Theorem 1.16 (The specified induced claw).**

$$\forall a \in \mathit{Nat},\; \forall b \in \mathit{Nat},\; \forall c \in \mathit{Nat},\; \left(\left(1 \le a \land \left(a \le b \land b \le c\right)\right) \land \left(\neg \left(a = 1 \land \left(b = 1 \land c = 1\right)\right)\right)\right) \Rightarrow \left(\exists e \in \operatorname{GraphEmbedding}\left(\operatorname{starGraph}\left(\operatorname{Fin}\left(4\right), 0\right), \operatorname{H}\left(a, b, c\right)\right),\; \operatorname{clawSupports}\left(e\right) = \operatorname{vector}\left(\left\{1\right\}, \left\{0\right\}, \left\{0, 2\right\}, \left\{0, 2\right\}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.induced_claw` (`✓ std3`). ∎

*Citation.* Haobo Ma and Wenlin Zhang (2026). *Strict log-concavity for Rather's three-prime zero-divisor problem and three-field products*. DOI: [10.5281/zenodo.24647405](https://doi.org/10.5281/zenodo.24647405). URL: <https://zenodo.org/records/24647405>.

*Commentary.*

For a positive ordered triple other than (1,1,1), ac is at least two. A vertex of support {2} is the center. One vertex of support {1} and two distinct vertices of support {1,3} are the leaves. The leaf supports all contain coordinate 1. The graph embedding preserves and reflects adjacency.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.H`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.adj_iff_disjoint`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.clawSupports`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.coeffUnimodal`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.coeffWeakLogConcave`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.independentDominationPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.independent_domination_polynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.induced_claw`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.maximalIndependentSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.maximal_independent_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.pairVertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.prime_triple_independent_domination_shape`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.starVertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.support`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph.well_covered_iff`
