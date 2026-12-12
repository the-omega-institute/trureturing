# Mixed multiplicative weights on maximal intersecting families

## Abstract

An explicit minimum and attaining families for mixed multiplicative weights on maximal intersecting families.

Mehdi-Nezhad's Problem 7.2 takes the ground set to be the first k positive integers, with k at least two. The type graph joins disjoint nonempty proper subsets. With positive cardinal weights each type has an independent fibre of that size, and adjacent types have completely joined fibres. Theorem 4.1 identifies independent dominating sets with unions of the fibres of maximal intersecting families. Section 4 defines the objective for arbitrary positive real weights directly as a finite-family minimum.

The problem takes positive real c and positive real factors t, with a factor strictly below one and a factor strictly above one. Theorem 4.4 handles all factors at most one by using nonnegative logarithms and a strictly increasing additive perturbation to select a cheaper member of each complementary pair. Proposition 6.5 handles all factors at least one by adding the full set, normalizing to biased product weights, and applying monotonicity and the uniform-bias intersection bound of Theorem 6.4. A star at a least factor attains that case.

**Definition 1.1 (Maximal intersecting families).**

$$\operatorname{MaximalIntersecting}\left(F\right) \Leftrightarrow \left(F \subseteq \operatorname{properTypes}\left(k\right) \land \left(\operatorname{Intersecting}\left(F\right) \land \left(\forall E \in \operatorname{powerset}\left(\operatorname{properTypes}\left(k\right)\right),\; \left(\operatorname{Intersecting}\left(E\right) \land F \subseteq E\right) \Rightarrow E = F\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.MaximalIntersecting` (`✓ std3`).

*Citation.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The type family consists of the nonempty proper subsets. Intersecting means any two members meet, including equal members. Maximality is by inclusion within the type family. The Lean ground set is Fin k, relabelled by subtracting one from each original label.

**Definition 1.2 (Weighted independent domination).**

$$\operatorname{independentDomination}\left(c, t, h\right) = \min_{F \in \operatorname{maximalFamilies}\left(k\right)} \operatorname{familyWeight}\left(c, t, F\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.independentDomination` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The objective takes the finite minimum of the family weights. Each family weight sums the type weights, and each type weight is c times the product of its coordinate factors. The argument h witnesses that the finite family collection is nonempty.

**Definition 1.3 (The candidate minimum).**

$$\operatorname{mixedValue}\left(c, t\right) = \frac{c}{2} \cdot \prod_{j \in H} (1 + t_{j}) \cdot \sum_{B \subseteq L} \min(t_{B}, t_{L \setminus B}) - c \cdot t_{U}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.mixedValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

Write t with a set subscript for the product of the factors in that set and use one for the empty product. L comprises the factors strictly below one. Its complement H includes the neutral factors. The final subtraction removes the contribution of the full ground set.

**Definition 1.4 (The low-coordinate threshold).**

$$\operatorname{minimizingFamily}\left(t, ell\right) = \{A \in \operatorname{properTypes}\left(k\right) \mid t_{\operatorname{inter}\left(A, L\right)} < t_{L \setminus \operatorname{inter}\left(A, L\right)} \lor \left(t_{\operatorname{inter}\left(A, L\right)} = t_{L \setminus \operatorname{inter}\left(A, L\right)} \land ell \in A\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.minimizingFamily` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

Compare the product on the low coordinates of a type with the product on their complement within L. At equality, select the type containing the specified low coordinate ell.

**Theorem 1.5 (Exact minimum and attainment for every low tie breaker).**

$$\forall k \in \mathbb{N},\; \forall c \in \mathbb{R},\; \forall t \in U \to \mathbb{R},\; \left(0 \le c \land \left(\left(\forall j \in U,\; 0 < t_{j}\right) \land \left(\exists j \in U,\; t_{j} < 1\right)\right)\right) \Rightarrow \left(\exists h \in \operatorname{Nonempty}\left(\operatorname{maximalFamilies}\left(k\right)\right),\; \operatorname{independentDomination}\left(c, t, h\right) = \operatorname{mixedValue}\left(c, t\right) \land \left(\forall ell \in L,\; \operatorname{MaximalIntersecting}\left(\operatorname{minimizingFamily}\left(t, ell\right)\right) \land \operatorname{familyWeight}\left(c, t, \operatorname{minimizingFamily}\left(t, ell\right)\right) = \operatorname{mixedValue}\left(c, t\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.result` (`✓ std3`). ∎

*Resolves.* `Problems/mehdi-nezhad-2026-mixed-weight-independent-domination` (proved) by `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mehdi-nezhad-2026-mixed-weight-independent-domination","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Elham Mehdi-Nezhad (2026). *Domination and maximal intersecting families in comaximal graphs of commutative rings*. DOI: [10.48550/arXiv.2611.08022](https://doi.org/10.48550/arXiv.2611.08022). URL: <https://arxiv.org/abs/2611.08022v1>.

*Commentary.*

The theorem covers every natural k, every nonnegative real c, and positive real factors with at least one factor strictly below one. It applies to Problem 7.2 because a positive c is nonnegative and the printed mixed domain supplies a factor below one.

The low coordinate ensures the ground set is nonempty. Maximality and intersection give one member of each complementary pair of proper types, as in Lemma 4.2 of the paper. Adding the full ground set gives a family on the Boolean cube that selects one member of every complementary pair and is closed under taking supersets.

Normalize the product weights on the cube by the product of one plus each factor. Set the factors in H to one to form the base weights. Their products have equality in the lattice log-supermodularity condition. The indicator of the extended family and the product tilt restoring the H factors are increasing, so Mathlib's FKG inequality makes the normalized family weight at the base no larger than at the original factors.

At the base, each pair contributes at least the cheaper product. Summing over all subsets counts each pair twice. Projection to L gives the same multiplicity for every low-coordinate subset, and the multiplicity cancels in the normalization. Multiplication by the nonnegative c preserves the inequality. Subtracting the weight of the full set gives the displayed lower bound.

On L strict inclusion decreases the product and increases its complementary product. The threshold is therefore increasing and chooses exactly one element of each low-coordinate pair, even in a tie. Its extension to the cube depends only on L, so the sum over H contributes the full product of one plus each H factor. Restricting to proper types gives a maximal intersecting family and attains the bound for every low tie breaker.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.MaximalIntersecting`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.independentDomination`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.minimizingFamily`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.mixedValue`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/MixedWeightIntersecting.result`
- Dependency: [D5/S3/Combinatorics/Graph/DUFStructure](../DUFStructure.md)
