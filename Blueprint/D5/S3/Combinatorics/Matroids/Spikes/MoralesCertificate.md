# Sign profiles certify the chirotope relation

## Abstract

Positive and negative endpoint masks determine balance of the signed products.

**Theorem 1.1 (The full signed chirotope relation).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each increasing five-element choice gives the signs obtained by appending an endpoint. Each increasing seven-element choice gives the signed cofactors obtained by deleting an endpoint. Positive and negative endpoint masks record these values.

The explicit tables agree with the computed masks on all increasing choices. For every pair drawn from the two deduplicated tables, same-sign matches are absent exactly when opposite-sign matches are absent. The resulting balance extends to every ordered five-tuple and seven-tuple.

**Theorem 1.2 (Three products at a common four-tuple).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope` with the four common entries at the start of both tuples. Deleting one of the common entries produces a zero term because it repeats in one factor.

For every ordered four-tuple and every a, b, c, d, write p(y,z) for the sign of the four-tuple followed by y, z. The terms p(a,b)p(c,d), −p(a,c)p(b,d), and p(a,d)p(b,c) are all zero or contain both signs.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.full_chirotope`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesAxiom](MoralesAxiom.md)
