# Exact sizes of strict complete extensions

## Abstract

Every number of additions at least two is possible, and a single addition is possible exactly outside the singletons {1} and {2}.

**Theorem 1.1 (Which numbers of added elements are possible).**

$$\operatorname{E}\left(T, n\right) \iff 2 \le n \lor (n = 1 \land T \neq \left\{1\right\} \land T \neq \left\{2\right\})$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaStrictExtensions.exists_strict_complete_extension_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let T be any finite set of positive integers, including the empty set. A strict complete extension is a finite positive set U properly containing T whose sum divides its product. Write E(T, n) for the existence of such a U with exactly n new elements.

If P and S are the product and sum of T and P is at least 3, adjoin (P−1)S. It is larger than S, hence fresh, and the resulting sum PS divides the resulting product (P−1)PS. Adjoining the current sum plus 3 as a preliminary step gives a fresh positive element and raises the product to at least 3. Repeating this step before the final completion gives any prescribed number of additions from 2 onward. The completing point specializes Dave Benson's formula x = mS/(P−m) at m = P−1. [Benson's MathOverflow answer](https://mathoverflow.net/a/495578)

For a single addition, the low-product inputs are the subsets of {1, 2}. The empty set extends to {1}, and {1, 2} extends to {1, 2, 3}. A fresh positive a cannot complete {1}, because a+1 exceeds the positive product a. For {2}, the ratio 2a/(a+2) lies strictly between 0 and 2. The only possible integer ratio is 1, which requires the already present a=2. Thus the minimum is two for these singletons and one for every other input.

Agama's Corollary 1 already gives a complete positive odd initial interval containing any finite positive input, which settles unrestricted existence in Conjecture 3.2. [Agama, Complete sets, arXiv v2, Corollary 1 and Conjecture 3.2](https://arxiv.org/pdf/1802.05124v2#page=5)

## References

- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaStrictExtensions.exists_strict_complete_extension_iff`
