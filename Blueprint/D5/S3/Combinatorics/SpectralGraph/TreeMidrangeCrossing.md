# The first-order law for a tree

## Abstract

The last midrange crossing is located by the adjacency spectrum of the full degree-two forest.

**Definition 1.1 (Increasing midrange rank).**

$$k = \operatorname{ceil}\left(\frac{n}{2}\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.midrank` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For a finite vertex type V put n equal to its cardinality. The rank k is one-based. A symmetric matrix's decreasing zero-based list gives the same eigenvalue at index n minus k. The list counts all multiplicities.

**Definition 1.2 (Number of leaves).**

$$p = \operatorname{card}\left(\operatorname{degreeOneVertices}\left(T\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.leaves` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

A leaf is a vertex of degree one. The deficit j is k minus p.

**Definition 1.3 (Full induced degree-two forest).**

$$F2 = \operatorname{induce}\left(T, V2\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.middleForest` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

The vertex set V₂ contains exactly the vertices of degree two in T. The adjacency on that subtype keeps each edge of T between two such vertices. Acyclicity is inherited from T.

**Definition 1.4 (Nikiforov matrix).**

$$\operatorname{Aalpha}\left(T\right) = \left(1 - alpha\right) \cdot \operatorname{A}\left(T\right) + alpha \cdot \operatorname{D}\left(T\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.alphaMatrix` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

A(T) is the real zero-one adjacency matrix and D(T) is the diagonal matrix of degrees. Their combination has mean eigenvalue α(2−2/n), since a tree has n−1 edges, the degree sum is twice the number of edges, and the adjacency diagonal vanishes.

**Definition 1.5 (Successful parameters).**

$$\operatorname{mem}\left(alpha, \operatorname{crossings}\left(T\right)\right) \Leftrightarrow \left(\left(\frac{1}{2} \le alpha \land alpha \le 1\right) \land \operatorname{lambdaK}\left(\operatorname{Aalpha}\left(T\right)\right) \le alpha \cdot \left(2 - \frac{2}{n}\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.crossings` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

This is the full success set on the closed interval from one half to one. A greatest element belongs to this set and is an upper bound for every member.

**Definition 1.6 (Forest eigenvalue with multiplicity).**

$$theta = \operatorname{thetaJ}\left(F2\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.forestEigenvalue` (`✓ std3`).

*Citation.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For 1 ≤ j ≤ the forest size, θ is the j-th increasing adjacency eigenvalue, with multiplicity. The decreasing list uses the forest size minus j as its zero-based index.

**Theorem 1.7 (Quantitative location of the greatest crossing).**

$$\left(\left(\operatorname{IsTree}\left(T\right) \land p < k\right) \land 5 \le n\right) \Rightarrow \left(\left(0 < j \land j \le \operatorname{card}\left(V2\right)\right) \land \left(\left(0 < kappa \land \left(9 \le n \cdot kappa \land 54 \le n \cdot kappa^{2}\right)\right) \Rightarrow \left(\exists alpha0 \in \operatorname{Real},\; \operatorname{IsGreatest}\left(\operatorname{crossings}\left(T\right), alpha0\right) \land \left|1 - alpha0 - \frac{2}{2 - n \cdot theta}\right| \le \frac{54}{kappa^{3} \cdot n^{2}}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.quantitative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For every finite simple tree with the displayed leaf deficit, the degree sum gives at most p−2 vertices of degree at least three. This gives the displayed rank bounds. Put κ=−θ and s=(1−α)/α. The centered matrix divided by α has middle block (2/n)I+sA(F₂). For 0 ≤ s ≤ 1/3 bound a mixed edge by x²/3+3s²y², with x at the outside vertex, and an outside edge by (x²+y²)/3. Summing and using the degrees gives comparison blocks whose outside inertia consists of p negative eigenvalues and all other eigenvalues positive. The two middle comparisons differ from (2/n)I+sA(F₂) by ±6s²I. Counting positive directions supplies both inequalities for the ordered eigenvalue. The parameter 3/(nκ) belongs to the success set, which is closed by continuity. At its smallest s₀, those inequalities and minimality give |2/n−κs₀| ≤ 6s₀². The map s to s/(1+s) does not increase distances on the nonnegative real axis. The map α=1/(1+s) reverses order on the full parameter interval and takes the smallest success to its greatest element α₀.

**Theorem 1.8 (Uniform first-order law).**

$$\forall delta \in \operatorname{Real},\; \forall epsilon \in \operatorname{Real},\; \left(0 < delta \land 0 < epsilon\right) \Rightarrow \left(\exists N \in \operatorname{Nat},\; \forall V \in \operatorname{Type},\; \forall T \in \operatorname{SimpleGraph}\left(V\right),\; \left(\left(\operatorname{IsTree}\left(T\right) \land p < k\right) \land N \le \operatorname{card}\left(V\right)\right) \Rightarrow \left(\left(0 < j \land j \le \operatorname{card}\left(V2\right)\right) \land \left(theta \le 0 - delta \Rightarrow \left(\exists alpha0 \in \operatorname{Real},\; \operatorname{IsGreatest}\left(\operatorname{crossings}\left(T\right), alpha0\right) \land \left|1 - alpha0 - \frac{2}{2 - n \cdot theta}\right| \le \frac{epsilon}{n}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Elvia P. Barturén; Elismar R. Oliveira; Vilmar Trevisan (2026). *The midrange A-alpha-eigenvalue of a tree: a sharp threshold beyond alpha = 1/2*. DOI: [10.48550/arXiv.2611.36281](https://doi.org/10.48550/arXiv.2611.36281). URL: <https://arxiv.org/html/2611.36281v1#S7.Thmtheorem3>.

*Commentary.*

For each fixed positive δ and each positive tolerance ε, a single N works for all finite vertex types and all eligible simple trees of size at least N. The rank j is valid for each such tree, and under θ ≤ −δ the greatest successful α₀ exists. The quantitative estimate applies once n is at least 5, 9/δ and 54/δ². Its error is bounded by 54/(δ³n²), which is at most ε/n once n is at least 54/(δ³ε). This is Conjecture 7.3.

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
