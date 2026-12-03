# Burnside bounds for simple graph isomorphism classes

## Abstract

The number of isomorphism classes of simple graphs of order n is asymptotic to the labeled count divided by n factorial. Grouping the nonidentity terms of the Burnside sum by permutation support also gives an explicit adjacent-order bound.

Write $\operatorname{graphCount}\left(n\right)$ for the number of graph isomorphism classes. Its normalization is $\frac{\operatorname{graphCount}\left(n\right) \cdot n!}{2^{\operatorname{choose}\left(n, 2\right)}}$.

**Definition 1.1 (Nonidentity remainder).**

$$\forall n : \mathbb{N}, \operatorname{nonidentityBurnsideRemainder}\left(n\right) = \sum_{p \in S_{n}, p \neq 1} \frac{2^{\operatorname{edgeOrbitCount}\left(p\right)}}{2^{\operatorname{choose}\left(n, 2\right)}}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.nonidentityBurnsideRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The identity permutation contributes one to the normalized sum. Each other contribution counts the edge sets fixed by its permutation, divided by the number of labeled graphs.

**Theorem 1.2 (Identity term and remainder).**

$$\forall n : \mathbb{N}, \operatorname{normalizedGraphCount}\left(n\right) = 1 + \operatorname{nonidentityBurnsideRemainder}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.normalizedGraphCount_eq_one_add_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separate the identity term in the exact Burnside count.

**Theorem 1.3 (Nonnegative remainder).**

$$\forall n : \mathbb{N}, 0 \leq \operatorname{nonidentityBurnsideRemainder}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each permutation contributes a nonnegative summand.

**Theorem 1.4 (Lower bound for the normalized count).**

$$\forall n : \mathbb{N}, 1 \leq \operatorname{normalizedGraphCount}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.one_le_normalizedGraphCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity term supplies the lower bound at every order.

**Theorem 1.5 (Edge orbits and fixed pairs).**

$$\forall n : \mathbb{N}, \forall p : S_{n}, 2 \cdot \operatorname{edgeOrbitCount}\left(p\right) \leq \operatorname{choose}\left(n, 2\right) + \lvert \{ e : \operatorname{PossibleEdge}\left(\operatorname{Fin}\left(n\right)\right) \mid \operatorname{permuteEdge}\left(p, e\right) = e \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.twice_edgeOrbitCount_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An orbit has either one fixed pair or at least two pairs.

**Theorem 1.6 (Fixed pairs and moved vertices).**

$$\forall n : \mathbb{N}, \forall p : S_{n}, \lvert \{ e : \operatorname{PossibleEdge}\left(\operatorname{Fin}\left(n\right)\right) \mid \operatorname{permuteEdge}\left(p, e\right) = e \} \rvert \leq \operatorname{choose}\left(n - \lvert \operatorname{supp}\left(p\right) \rvert, 2\right) + \frac{\lvert \operatorname{supp}\left(p\right) \rvert}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.fixedEdgeCount_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed unordered pair consists of two fixed vertices or a transposition. The latter pairs are disjoint and use moved vertices.

**Theorem 1.7 (Orbit deficit from support size).**

$$\forall n : \mathbb{N}, \forall p : S_{n}, \frac{\lvert \operatorname{supp}\left(p\right) \rvert \cdot (2 \cdot n - \lvert \operatorname{supp}\left(p\right) \rvert - 2)}{4} \leq \operatorname{choose}\left(n, 2\right) - \operatorname{edgeOrbitCount}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.edgeOrbitCount_deficit_of_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine the fixed-pair estimate with the lower bound on the sizes of nontrivial orbits. The deficit and this bound are compared in the real numbers.

**Theorem 1.8 (Linear lower bound for the orbit deficit).**

$$\forall n : \mathbb{N}, \forall p : S_{n}, \frac{\lvert \operatorname{supp}\left(p\right) \rvert \cdot (n - 2)}{4} \leq \operatorname{choose}\left(n, 2\right) - \operatorname{edgeOrbitCount}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.edgeOrbitCount_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The support has size at most n. The subtraction of two in the lower bound is in the real numbers.

**Theorem 1.9 (Number of permutations with prescribed support size).**

$$\forall n : \mathbb{N}, \forall k : \mathbb{N}, \lvert \{ p \in S_{n} \mid \lvert \operatorname{supp}\left(p\right) \rvert = k \} \rvert \leq n^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.card_permutations_with_support_size_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the support and restrict the permutation to that subset. For each subset of size k, there are at most k factorial restrictions.

**Definition 1.10 (Base for the support estimate).**

$$\forall n : \mathbb{N}, \operatorname{burnsideBase}\left(n\right) = 2^{-\frac{n - 2}{4}}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideBase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exponent is real, including at the small orders.

**Definition 1.11 (Geometric ratio of the support estimate).**

$$\forall n : \mathbb{N}, \operatorname{burnsideRate}\left(n\right) = n \cdot \operatorname{burnsideBase}\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The factor n accounts for the upper bound on the number of permutations at each support size.

**Theorem 1.12 (Finite geometric majorant).**

$$\forall n : \mathbb{N}, \operatorname{nonidentityBurnsideRemainder}\left(n\right) \leq \sum_{k = 2}^{n} \operatorname{burnsideRate}\left(n\right)^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_le_finite_geometric_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Group the nonidentity terms by the number of moved vertices. A nonidentity permutation moves at least two vertices.

**Theorem 1.13 (Geometric tail bound).**

$$\forall n : \mathbb{N}, \operatorname{burnsideRate}\left(n\right) < 1 \longrightarrow \operatorname{nonidentityBurnsideRemainder}\left(n\right) \leq \frac{\operatorname{burnsideRate}\left(n\right)^{2}}{1 - \operatorname{burnsideRate}\left(n\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_le_geometric_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the geometric ratio is less than one, summing the infinite tail bounds the finite sum.

**Theorem 1.14 (Geometric ratio tends to zero).**

$$\lim_{n \to \infty} \operatorname{burnsideRate}\left(n\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ratio is a constant times n times a fixed geometric sequence whose base lies between zero and one.

**Theorem 1.15 (Nonidentity contribution tends to zero).**

$$\lim_{n \to \infty} \operatorname{nonidentityBurnsideRemainder}\left(n\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.nonidentityBurnsideRemainder_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The remainder is squeezed between zero and the eventual geometric tail bound.

**Theorem 1.16 (Normalized graph count tends to one).**

$$\lim_{n \to \infty} \operatorname{normalizedGraphCount}\left(n\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.normalizedGraphCount_tendsto_one` (`✓ std3`). ∎

*Citation.* Philippe Flajolet and Robert Sedgewick (2009). *Analytic Combinatorics*. URL: <https://algo.inria.fr/flajolet/Publications/book.pdf>.

*Commentary.*

This is the classical unlabeled graph-count asymptotic credited to Pólya in Flajolet and Sedgewick, Example II.5. The Lean proof adds the identity term to the vanishing remainder.

**Theorem 1.17 (Normalized ratio of adjacent counts).**

$$\lim_{n \to \infty} \frac{\frac{n \cdot \operatorname{graphCount}\left(n\right)}{\operatorname{graphCount}\left(n + 1\right)}}{(n) \cdot (n + 1) \cdot (\frac{1}{2})^{n}} = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_normalized_ratio_tendsto_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized ratio agrees eventually with the quotient of the normalized counts at n and n+1.

**Theorem 1.18 (Adjacent graph-count equivalence).**

$$\frac{n \cdot \operatorname{graphCount}\left(n\right)}{\operatorname{graphCount}\left(n + 1\right)} \sim (n) \cdot (n + 1) \cdot (\frac{1}{2})^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_ratio_isEquivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equivalence is as the order tends to infinity through the natural numbers.

**Theorem 1.19 (Predecessor graph-count equivalence).**

$$\frac{n - 1 \cdot \operatorname{graphCount}\left(n - 1\right)}{\operatorname{graphCount}\left(n\right)} \sim (n) \cdot (n - 1) \cdot (\frac{1}{2})^{n - 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.predecessorGraphCount_ratio_isEquivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift the index to the target order n. This is the quotient bounding the exceptional proportion in Lin and Pierson's Question 4.2.10.

**Theorem 1.20 (Uniform geometric ratio bound).**

$$\forall n : \mathbb{N}, 24 \leq n \longrightarrow \operatorname{burnsideRate}\left(n\right) < \frac{3}{5}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate_lt_three_fifths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ratio at 24 is less than three fifths and subsequent terms are nonincreasing.

**Theorem 1.21 (Uniform remainder bound).**

$$\forall n : \mathbb{N}, 24 \leq n \longrightarrow \operatorname{nonidentityBurnsideRemainder}\left(n\right) < \frac{9}{10}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_lt_nine_tenths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the geometric tail bound with the strict bound of three fifths on its ratio.

**Theorem 1.22 (Explicit bound on the adjacent graph-count ratio).**

$$\forall n : \mathbb{N}, 24 \leq n \longrightarrow \frac{n \cdot \operatorname{graphCount}\left(n\right)}{\operatorname{graphCount}\left(n + 1\right)} \leq 2 \cdot ((n) \cdot (n + 1) \cdot (\frac{1}{2})^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_ratio_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized count at n is below two and that at n+1 is at least one. At target order n+1 this yields the failure bound starting at order 25.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_normalized_ratio_tendsto_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_ratio_isEquivalent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.adjacentGraphCount_ratio_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideBase`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate_lt_three_fifths`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.burnsideRate_tendsto_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.card_permutations_with_support_size_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.edgeOrbitCount_deficit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.edgeOrbitCount_deficit_of_support`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.fixedEdgeCount_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.nonidentityBurnsideRemainder`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.nonidentityBurnsideRemainder_tendsto_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.normalizedGraphCount_eq_one_add_remainder`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.normalizedGraphCount_tendsto_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.one_le_normalizedGraphCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.predecessorGraphCount_ratio_isEquivalent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_le_finite_geometric_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_le_geometric_tail`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_lt_nine_tenths`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.remainder_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds.twice_edgeOrbitCount_le`
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/EdgeOrbits](EdgeOrbits.md)
