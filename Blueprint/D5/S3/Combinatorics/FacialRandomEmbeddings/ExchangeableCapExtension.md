# Finite exchangeability of the capped diamond law

## Abstract

The literal retained-pin cap law has an exact finite exchangeability frontier.

**Theorem 1.1 (Suffix marginalization sums every labelled suffix).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.fiber_is_literal_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.fiber_is_literal_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The suffix list enumerates the numbers of caps with multiplicity. The two branches at each step keep the original cap count or add one.

**Theorem 1.2 (The sharp extension length for the actual deficit-ten mask counts).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.literal_extension_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.literal_extension_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix at least two retained caps and let m≥3 be the number of other sites. Use the literal counts of original flags with an exact cap mask and deficit ten beyond the retained caps. Divide out the common positive factor. Nonnegative weights depending only on the total cap count extend all these mask weights across r new sites with positive total mass exactly when r≤floor(7(m−1)/9). Zero observed triple mass forces the relevant extension weights above two marks to vanish. The three remaining equations force the singleton weight to be 252(m−1)−324r, and the empty and two-cap weights admit nonnegative choices at every allowed r.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.fiber_is_literal_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.literal_extension_iff`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit](DiamondCapLabelledDeficit.md)
