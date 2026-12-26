# Orthant Locality Radius: Pair Bound and Sign Games

## Abstract

Hole positions at the corners of the neighbour blocks turn the orthant locality radius into a sign-matrix game.

Write r(n,d) for the least radius of OrthantLocality: the least ρ for which a ρ-local cell map T on {0, …, 2n−1}^d satisfies U∘T = G∘U, where U reads full orthant blocks of side n and G takes the OR over the closed Hamming neighbourhood of each block label. By the hole criterion, r(n,d) is the least ρ such that, for every choice of one hole h_0 in the block B_0 and one hole h_i in each neighbour block B_{e_i}, some cell of B_0 lies within Manhattan distance ρ of all d+1 holes.

For a cell p of B_0 put s_k = 2p_k − (n−1). A hole of B_{e_i} at a corner, with coordinate 2n−1 on axis i and 0 or n−1 elsewhere, satisfies 2 dist(p,h) = (d+2)(n−1) + 2 + (A s)_i for a sign row A_i with A_ii = −1. When n is even, s ranges over the odd integer vectors with |s_k| ≤ n−1. This is the source of the two games below.

**Theorem 1.1 (The sign game is a largest threshold).**

$$\begin{aligned}\forall n, d \in \mathbb{N}, n \ge 2 \land d \ge 1 \Rightarrow\\\delta_{n}(d) = \max \{k \in \mathbb{Z} \mid \exists A \in \{-1, 1\}^{d \times d}, \forall s \in S_{n}, \exists i, k \le (A s)_{i}\},\\S_{n} = \{s \in \mathbb{Z}^{d} \mid \forall j, s_{j} \operatorname{odd} \land \left|s_{j}\right| \le n - 1\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.delta_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number δ_n(d) is defined as the max over sign matrices A in {−1,1}^{d×d} of the min over s in S_n of the max over rows i of (A s)_i. The statement says that this max-min is attained and equals the largest threshold k that some single sign matrix forces on every vector of S_n.

**Theorem 1.2 (The punctured sign game is a largest threshold).**

$$\begin{aligned}\forall d \in \mathbb{N}, d \ge 1 \Rightarrow\\\varepsilon\left(d\right) = \max \{k \in \mathbb{Z} \mid \exists A \in \{-1, 1\}^{d \times d}, \exists \sigma \in \{-1, 1\}^{d},\\\forall s \in \{-1, 1\}^{d}, (\exists i, k \le (A s)_{i}) \lor k \le \langle \sigma, s\rangle - 4\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.eps_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here ⟨σ,s⟩ is the dot product. The number ε(d) is defined as the max over A and σ of the min over s in {−1,1}^d of max(max_i (A s)_i, ⟨σ,s⟩ − 4). The extra term records the hole h_0 of the target block. If h_0 has coordinates 0 or n−1 with signs σ, then 2 dist(p,h_0) = d(n−1) + ⟨σ,s⟩ = (d+2)(n−1) + 2 + (⟨σ,s⟩ − 2n), and 2n = 4 for width two.

**Theorem 1.3 (Two holes give a lower bound, exact for odd width).**

$$\begin{aligned}\forall n, d \in \mathbb{N}, n \ge 1 \land d \ge 2 \Rightarrow\\P\left(n, d\right) \le r\left(n, d\right) \land (n \operatorname{odd} \Rightarrow r\left(n, d\right) = P\left(n, d\right)),\\P\left(n, d\right) = \left\lfloor\frac{(d + 2)(n - 1) + 1}{2}\right\rfloor + 1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.pairBound_le_localityRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number P(n,d) equals ⌈(d+2)(n−1)/2⌉ + 1. The holes (2n−1, 0, 0, …) in B_{e_1} and (0, 2n−1, n−1, …, n−1) in B_{e_2} are at Manhattan distance (d+2)(n−1) + 2, so by the triangle inequality a common observer is at distance at least half of that, rounded up, from one of them, and this is P(n,d). For odd n = 2m+1 the central cell (m, …, m) is within (d+2)m + 1 = P(n,d) of every hole of the closed neighbourhood. For d = 3 this is the width-n radius of WideOctantLocality.

**Theorem 1.4 (Even width is bracketed by the sign games).**

$$\begin{aligned}\forall n, d \in \mathbb{N}, n \operatorname{even} \land n \ge 2 \land d \ge 1 \Rightarrow\\(d + 2)(n - 1) + 2 + \delta_{n}(d) \le 2r\left(n, d\right) \le (d + 2)(n - 1) + 2 + \max(\delta_{2}(d), d - 2n) \land\\(d \le 2n + \delta_{2}(d) \land \delta_{n}(d) = \delta_{2}(d) \Rightarrow 2r\left(n, d\right) = (d + 2)(n - 1) + 2 + \delta_{n}(d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.localityRadius_even_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put L = (d+2)(n−1)/2 + 1; the bounds read L + δ_n(d)/2 ≤ r(n,d) ≤ L + max(δ_2(d), d−2n)/2. For the lower bound, take an optimal sign matrix A and multiply each column j by −A_jj; this makes the diagonal −1 and maps S_n to itself. Place the hole of B_{e_i} at the corner given by row i. Any observer p then has a row with 2 dist(p,h_i) ≥ (d+2)(n−1) + 2 + δ_n(d).

For the upper bound, n = 2m and the observers are the central cells with coordinates m−1 or m, encoded by s in {−1,1}^d. A hole coordinate below m or at least m gives a sign, so the holes give a sign matrix, and the game value δ_2(d) supplies an s whose cell is close to every neighbour hole. The hole of B_0 is within dn/2 of that cell, and dn = (d+2)(n−1) + 2 + (d−2n), which is the source of the term d−2n. When d ≤ 2n + δ_2(d) and δ_n(d) = δ_2(d), the two bounds meet.

**Theorem 1.5 (Width two is given exactly by the punctured game).**

$$\forall d \in \mathbb{N}, d \ge 1 \Rightarrow 2r\left(2, d\right) = d + 4 + \varepsilon\left(d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.localityRadius_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n = 2 every cell of B_0 is central, and every hole coordinate off its own axis is 0 or 1, which is extreme. The corner argument and the central-cell argument then compute the same quantity, now including the hole of the target block, and give the exact value in every dimension d ≥ 1.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.delta_isGreatest`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.eps_isGreatest`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.localityRadius_even_bounds`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.localityRadius_two`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds.pairBound_le_localityRadius`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/OrthantLocality](OrthantLocality.md)
