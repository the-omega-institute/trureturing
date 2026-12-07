# The first-order law for a tree

## Abstract

The last midrange crossing is located by the adjacency spectrum of the full degree-two forest.

**Definition 1.1 (Increasing midrange rank).**

$$\forall n \in \operatorname{Nat},\; \operatorname{midrank}\left(n\right) = \operatorname{ceil}\left(\frac{n}{2}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.midrank` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

The rank k is one-based. A symmetric matrix's decreasing zero-based list gives the same eigenvalue at index n minus k. The list counts all multiplicities.

**Definition 1.2 (Number of leaves).**

$$\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)], \operatorname{leaves}\left(T\right) = \operatorname{card}\left(\{v \in V \mid \operatorname{degree}\left(T, v\right) = 1\}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.leaves` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

A leaf is a vertex of degree one. The deficit j is k minus p.

**Definition 1.3 (Full induced graph on degree-two vertices).**

$$\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)], \operatorname{let} V_{2} := \{v \in V \mid \operatorname{degree}\left(T, v\right) = 2\}, \operatorname{middleForest}\left(T\right) = \operatorname{induce}\left(T, V_{2}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.middleForest` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

The vertex set V₂ contains exactly the vertices of degree two. The induced graph keeps each edge between two such vertices. For a tree this induced graph is a forest by inheritance of acyclicity.

**Definition 1.4 (Nikiforov matrix).**

$$\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)], \forall alpha \in \operatorname{Real},\; \operatorname{alphaMatrix}\left(T, alpha\right) = \left(1 - alpha\right) \cdot \operatorname{adjMatrix}\left(T\right) + alpha \cdot \operatorname{degMatrix}\left(T\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.alphaMatrix` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

The adjacency and degree matrices are real. The adjacency entries are zero or one and the degree matrix is diagonal.

**Definition 1.5 (Successful parameters).**

$$\begin{aligned}&\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)],\\&\operatorname{let} n := \operatorname{card}\left(V\right), \operatorname{let} k := \operatorname{ceil}\left(\frac{n}{2}\right), \forall (h_{n} : 0 < n) (alpha : \operatorname{Real}),\\&alpha \in \operatorname{crossings}\left(T, h_{n}\right) \Leftrightarrow \left(alpha \in [\frac{1}{2},1] \land \left(lambda_{k}\right)\left(\operatorname{alphaMatrix}\left(T, alpha\right)\right) \le \frac{\operatorname{trace}\left(\operatorname{alphaMatrix}\left(T, alpha\right)\right)}{n}\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.crossings` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For a finite simple graph of positive order, λₖ is the k-th increasing eigenvalue with multiplicity. When T is a tree and n is positive, the trace mean equals α(2−2/n). The adjacency diagonal vanishes and the degree sum is twice the number of edges, which is 2(n−1) for a tree. A greatest element belongs to the full success set and is an upper bound for each member.

**Definition 1.6 (Induced adjacency eigenvalue with multiplicity).**

$$\begin{aligned}&\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)],\\&\operatorname{let} V_{2} := \{v \in V \mid \operatorname{degree}\left(T, v\right) = 2\}, \operatorname{let} F_{2} := \operatorname{induce}\left(T, V_{2}\right),\\&\forall (j : \operatorname{Nat}) (h_{j} : 0 < j) (h_{card} : j \le \operatorname{order}\left(F_{2}\right)),\\&\operatorname{forestEigenvalue}\left(T, j, h_{j}, h_{card}\right) = \left(lambda_{j}\right)\left(\operatorname{adjMatrix}\left(F_{2}\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.forestEigenvalue` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

The value is the j-th increasing eigenvalue, with multiplicity. The decreasing list uses the size of V₂ minus j as its zero-based index.

**Theorem 1.7 (Quantitative location of the greatest crossing).**

$$\begin{aligned}&\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)],\\&\operatorname{let} n := \operatorname{card}\left(V\right), \operatorname{let} p := \operatorname{leaves}\left(T\right), \operatorname{let} k := \operatorname{ceil}\left(\frac{n}{2}\right), \operatorname{let} j := k - p,\\&\operatorname{let} V_{2} := \{v \in V \mid \operatorname{degree}\left(T, v\right) = 2\}, \operatorname{let} F_{2} := \operatorname{induce}\left(T, V_{2}\right),\\&\operatorname{IsTree}\left(T\right) \land \left(5 \le n \land p < k\right) \Rightarrow\\&\exists (h_{j} : 0 < j) (h_{card} : j \le \operatorname{order}\left(F_{2}\right)),\\&\operatorname{let} theta := \operatorname{forestEigenvalue}\left(T, j, h_{j}, h_{card}\right), \operatorname{let} kappa := -theta,\\&0 < kappa \land \left(9 \le n \cdot kappa \land 54 \le n \cdot kappa^{2}\right) \Rightarrow\\&\exists (h_{n} : 0 < n) (alpha_{0} : \operatorname{Real}), \operatorname{IsGreatest}\left(\operatorname{crossings}\left(T, h_{n}\right), alpha_{0}\right) \land \left|1 - alpha_{0} - \frac{2}{2 - n \cdot theta}\right| \le \frac{54}{kappa^{3} \cdot n^{2}}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.quantitative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For every finite simple tree with the displayed leaf deficit, the degree sum gives at most p−2 vertices of degree at least three. The order of F₂ is the cardinality of V₂. The degree count gives both displayed rank witnesses. The hypothesis n ≥ 5 supplies the positive-order witness for the full crossing set. Put κ=−θ and s=(1−α)/α. The centered matrix divided by α has middle block (2/n)I+sA(F₂). For 0 ≤ s ≤ 1/3 bound a mixed edge by x²/3+3s²y², with x at the outside vertex, and an outside edge by (x²+y²)/3. Summing and using the degrees gives comparison blocks whose outside inertia consists of p negative eigenvalues and all other eigenvalues positive. The two middle comparisons differ from (2/n)I+sA(F₂) by ±6s²I. Counting positive directions supplies both inequalities for the ordered eigenvalue. The parameter 3/(nκ) belongs to the success set, which is closed by continuity. At its smallest s₀, those inequalities and minimality give |2/n−κs₀| ≤ 6s₀². The map s to s/(1+s) does not increase distances on the nonnegative real axis. The map α=1/(1+s) reverses order on the full parameter interval and takes the smallest success to its greatest element α₀.

**Theorem 1.8 (Uniform first-order law).**

$$\begin{aligned}&\forall (delta : \operatorname{Real}) (epsilon : \operatorname{Real}), 0 < delta \land 0 < epsilon \Rightarrow \exists (N : \operatorname{Nat}),\\&\forall (V : \operatorname{Type}) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] (T : \operatorname{SimpleGraph}\left(V\right)) [\operatorname{DecidableRel}\left(T.\operatorname{Adj}\right)],\\&\operatorname{let} n := \operatorname{card}\left(V\right), \operatorname{let} p := \operatorname{leaves}\left(T\right), \operatorname{let} k := \operatorname{ceil}\left(\frac{n}{2}\right), \operatorname{let} j := k - p,\\&\operatorname{let} V_{2} := \{v \in V \mid \operatorname{degree}\left(T, v\right) = 2\}, \operatorname{let} F_{2} := \operatorname{induce}\left(T, V_{2}\right),\\&\operatorname{IsTree}\left(T\right) \land \left(N \le n \land p < k\right) \Rightarrow\\&\exists (h_{j} : 0 < j) (h_{card} : j \le \operatorname{order}\left(F_{2}\right)),\\&\operatorname{let} theta := \operatorname{forestEigenvalue}\left(T, j, h_{j}, h_{card}\right), \operatorname{let} kappa := -theta,\\&theta \le -delta \Rightarrow\\&\exists (h_{n} : 0 < n) (alpha_{0} : \operatorname{Real}), \operatorname{IsGreatest}\left(\operatorname{crossings}\left(T, h_{n}\right), alpha_{0}\right) \land \left|1 - alpha_{0} - \frac{2}{2 - n \cdot theta}\right| \le \frac{epsilon}{n}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result` (`✓ std3`). ∎

*Resolves.* `Problems/barturen-oliveira-trevisan-2026-conjecture-7-3` (proved) by `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barturen-oliveira-trevisan-2026-conjecture-7-3","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For each fixed positive δ and each positive tolerance ε, a single N works for all finite vertex types and all eligible simple trees of size at least N. The order of F₂ is the cardinality of V₂, and the rank j is valid for each such tree. Under θ ≤ −δ the greatest successful α₀ exists. The quantitative estimate applies once n is at least 5, 9/δ and 54/δ². Its error is bounded by 54/(δ³n²), which is at most ε/n once n is at least 54/(δ³ε). This is Conjecture 7.3.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.alphaMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.crossings`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.forestEigenvalue`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.leaves`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.middleForest`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.midrank`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.quantitative`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/BonettoSignature](BonettoSignature.md)
- Dependency: [D5/S3/QuadraticForms/StructuredRankOneInertia](../../QuadraticForms/StructuredRankOneInertia.md)
