# Chandran–Sahoo Question 3.1

## Abstract

An induced complete multipartite family refutes the uniform cubicity upper bound.

**Definition 1.1 (Proposed eventual upper bound).**

$$\exists C \in \mathbb{N},\; \exists N_{0}: \mathbb{N}, \forall N \in \mathbb{N},\; 2 \le N \Rightarrow \left(N_{0} \le N \Rightarrow \left(\exists d \in \mathbb{N},\; \exists f \in \mathrm{Vertex}\left(N\right) \to \mathrm{Fin}\left(d\right) \to \mathbb{R},\; \mathrm{UnitCube}\left(\mathrm{Gamma}\left(N\right), f\right) \land d \le C \times (\mathrm{a}\left(N\right) + \mathrm{L}\left(N\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.claim` (`✓ std3`).

*Citation.* L. Sunil Chandran and Suraj Kumar Sahoo (2025). *Boxicity of Zero Divisor Graphs*. DOI: [10.48550/arXiv.2505.12376](https://doi.org/10.48550/arXiv.2505.12376). URL: <https://arxiv.org/abs/2505.12376v1>.

*Commentary.*

The vertices of the zero-divisor graph are the nonzero residues in Z/NZ with a nonzero annihilator. Distinct residues are adjacent exactly when their product vanishes. The representation predicate says that for distinct vertices adjacency is equivalent to their lower endpoints differing by at most one in every coordinate. This is the intersection criterion for products of closed unit intervals. A common positive cube side length is normalized by dividing the lower endpoints by that length.

The proposed bound quantifies over a constant C and a cutoff N₀. At every N at least two and at least N₀, there must be a representation of dimension at most C times a(N) plus C times L(N), where a(N) counts distinct primes dividing N and L(N) is the ceiling of the base-two logarithm. For N at least two, the ceiling lies between the logarithm and twice the logarithm. Base change and rounding the constant and cutoff up preserve the eventual big-O assertion.

**Theorem 1.2 (Refutation).**

$$\neg (\exists C \in \mathbb{N},\; \exists N_{0}: \mathbb{N}, \forall N \in \mathbb{N},\; 2 \le N \Rightarrow \left(N_{0} \le N \Rightarrow \left(\exists d \in \mathbb{N},\; \exists f \in \mathrm{Vertex}\left(N\right) \to \mathrm{Fin}\left(d\right) \to \mathbb{R},\; \mathrm{UnitCube}\left(\mathrm{Gamma}\left(N\right), f\right) \land d \le C \times (\mathrm{a}\left(N\right) + \mathrm{L}\left(N\right))\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/chandran-sahoo-question-3-1` (refuted) by `D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chandran-sahoo-question-3-1","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* L. Sunil Chandran and Suraj Kumar Sahoo (2025). *Boxicity of Zero Divisor Graphs*. DOI: [10.48550/arXiv.2505.12376](https://doi.org/10.48550/arXiv.2505.12376). URL: <https://arxiv.org/abs/2505.12376v1>.

*Acknowledgement.* Sriparna Chattopadhyay, Kamal Lochan Patra and Binod Kumar Sahoo (2019). *Laplacian eigenvalues of the zero divisor graph of the ring Z_n*. DOI: [10.1016/j.laa.2019.08.015](https://doi.org/10.1016/j.laa.2019.08.015). URL: <https://arxiv.org/abs/1903.07841v1>.

*Acknowledgement.* Matthew Young (2015). *Adjacency matrices of zero-divisor graphs of integers modulo n*. DOI: [10.2140/involve.2015.8.753](https://doi.org/10.2140/involve.2015.8.753). URL: <https://msp.org/involve/2015/8-5/involve-v8-n5-p05-p.pdf>.

*Commentary.*

Let a be at least two, let P be the product of the first a primes and take N = P³. For each prime pᵢ put bᵢ = P/pᵢ and take the residues P bᵢ + P²t for 0 ≤ t < P. All lie strictly between 0 and P³, and the nonzero residue P² annihilates them. The bᵢ are distinct in the interval from 1 to P−1, so the remainders modulo P² distinguish parts. Within a part, distinct t give distinct residues.

For distinct i and j, P divides bᵢbⱼ, so all cross products vanish modulo P³. Within part i, pᵢ divides neither factor bᵢ + Pt of the product after removing P². Thus the residues induce a complete a-partite graph with P vertices per part. The family also has an induced three-vertex path. A common side length of zero would make intersection equivalent to equality of the representing points, so that degenerate case cannot represent the family.

The geometry uses the classical complete multipartite cubicity bound of Roberts. The Lean proof derives the lower bound directly. Each coordinate separates pairs within at most one part, since the four cross distances between two such pairs are at most one. For one part, compare the vertex coordinates with a fixed vertex of another part. On each separating coordinate the two half-intervals give a binary choice. Distinct vertices have different codes, so P ≤ 2^dᵢ for the dᵢ coordinates assigned to that part. Multiplying and using disjointness gives Pᵃ ≤ 2ᵈ.

The number of distinct prime factors of N is a. Choose a = 5C + N₀ + 2. Since P ≥ 2ᵃ, N exceeds the cutoff. A representation within the proposed bound would give 2ᵈ ≤ (2ᵃ)ᶜ(2^L(N))ᶜ ≤ Pᶜ(2N)ᶜ ≤ P^(5C) < Pᵃ. This contradicts the coding bound.

A second derivation of the same asymptotic contradiction follows from Chattopadhyay, Patra and Sahoo’s 2019 gcd decomposition (Lemmas 2.3–2.4 and 2.7). With P a product of a distinct odd primes, the classes of gcd P²/pᵢ modulo P³ induce a complete multipartite graph. The class sizes are φ(Ppᵢ) = pᵢφ(P) by Young’s 2015 Proposition 2.1. Since p−1 ≥ √p for every odd prime p, each size is at least √P. The classical multipartite bound then gives cubicity at least (a/2) log₂ P, yielding a ratio of at least a/8 to a + log₂(P³). The gcd decomposition and class counts are published results of those authors. The asymptotic contradiction is a deduction from those results and Roberts’s classical multipartite bound. The reviewed material contained no earlier explicit statement of the cubicity refutation. Publication priority remains unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/ChandranSahooCubicityRefutation.result`
