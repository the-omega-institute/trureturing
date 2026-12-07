# Bergman's Question 4.4 is false

## Abstract

A connected finite counterexample to Bergman's Question 4.4 on products of posets.

**Definition 1.1 (The universal equality assertion).**

$$claim$$

*Formalization.* `D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.claim` (`✓ std3`).

*Citation.* George M. Bergman (2026). *Some frustrating questions on dimensions of products of posets*. DOI: [10.1016/j.disc.2026.115002](https://doi.org/10.1016/j.disc.2026.115002). URL: <https://arxiv.org/abs/2312.12615v4>.

*Commentary.*

The claim quantifies over nonempty partial orders, connectedness, exact chain-product dimension, and exact absorbency. It includes both prerequisites from equation (4.5) and asserts the upper-bound equality for the product.

**Theorem 1.2 (A connected counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* George M. Bergman (2026). *Some frustrating questions on dimensions of products of posets*. DOI: [10.1016/j.disc.2026.115002](https://doi.org/10.1016/j.disc.2026.115002). URL: <https://arxiv.org/abs/2312.12615v4>.

*Commentary.*

Take P to be the standard example S3 times the two-element chain. Take Q to be the three-element V-poset with one minimum and two incomparable covers. Both comparability graphs are connected.

The explicit chain embeddings and standard-example lower bounds give dim(P) = 3, dim(Q) = 2, and dim(P times Q) = 3. The arbitrary-chain embeddings and two-chain obstructions give abs(P) = abs(Q) = 1. The prerequisites are 1 <= 2 and 1 <= 3, while the upper expression in (4.5) is 4. Thus the claimed equality fails.

The same values hold when the two-element factor is replaced by any small linear order C containing a strictly ordered pair. A fixed chain point gives the S3 dimension lower bound and links the fibers for connectivity. The ordered pair embeds the two-element chain, so the same two-chain obstruction still gives abs(S3 times C) = 1. The product with V still has exactly three coordinates in the chain-product dimension. For a singleton chain C, S3 times C is order-isomorphic to S3 and has absorbency 2 by Bergman's (4.2), so both prerequisites still hold and the upper bound in (4.5) equals the product dimension, 3 + 2 - max(2, 1) = 3.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.result`
