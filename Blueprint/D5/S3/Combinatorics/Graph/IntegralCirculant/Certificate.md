# Soundness of packed moment certificates

## Abstract

A verified strict ordering of moment vectors makes the ordinary multiset injective on the mask domain.

**Theorem 1.1 (Moments of the expanded multiset).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.key_of_multiset_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.key_of_multiset_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For arbitrary natural numbers p, q, r and mask indices a, b, equality of the expanded integer multisets from rows(p,q,r,a) and rows(p,q,r,b) implies equality of the key vectors. Each key consists of the spectral power sums of degrees 2, 3, 4 and 5, with each row value repeated according to its row weight.

**Theorem 1.2 (From checked blocks to mask injectivity).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.spectrum_injective_of_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.spectrum_injective_of_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For arbitrary natural p, q, r and packed ordering, let data be a list of triples of natural numbers. Assume data equals the packed rows of rowData(p,q,r), all row partials fit, and each block k from 0 through 15 passes checkFastBlock at offset 128k with length 128 for k below 15 and 127 for k equal to 15. Then any two masks a,b below 2048 with equal expanded integer spectrum multisets are equal. Strict adjacent comparison of the four moment keys gives 2048 distinct keys and distinct mask indices, hence the packed permutation covers the mask domain. At order 315 = 3² · 5 · 7, the certificate data contain the packed ordering witness315 and a proof that all sixteen blocks pass. The 45t proof consumes those fields in the branch t = 7. Soundness gives the mask injectivity used to recover the divisor set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.key_of_multiset_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.spectrum_injective_of_blocks`
