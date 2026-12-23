# A counterexample to the unrestricted (1, 2) Table 8 reading

## Abstract

The unrestricted reading of the (1, 2) cell of Table 8 predicts two zeros modulo six, but the exact period has one.

**Definition 1.1 (The unrestricted Table 8 reading).**

$$claim \Leftrightarrow (\forall a \in \mathbb{Z}, m \in \mathbb{N}, n \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N}, r \in \mathbb{N},\; (\left(\left(\left(\left(\left(\left(2 < \left|a\right| \land 1 < m\right) \land 1 < n\right) \land \operatorname{P}\left(a, m, p\right)\right) \land \operatorname{P}\left(a, n, q\right)\right) \land \operatorname{P}\left(a, \operatorname{lcm}\left(m, n\right), r\right)\right) \land \operatorname{Z}\left(a, m, p\right) = 1\right) \land \operatorname{Z}\left(a, n, q\right) = 2) \Rightarrow \operatorname{Z}\left(a, \operatorname{lcm}\left(m, n\right), r\right) = 2)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.claim` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The recurrence starts at zero and one and satisfies Fₙ₊₂ = aFₙ₊₁ − Fₙ. For a modulus d, P(a,d,p) says that p is the least positive period from index zero, and Z(a,d,p) counts zero residues at indices from zero through p − 1. The (1, 2) cell predicts two zeros at the least common multiple for nondegenerate a and all moduli greater than one.

**Theorem 1.2 (The unrestricted reading is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/benfield-lippard-table8-1-2-refutation` (refuted) by `D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benfield-lippard-table8-1-2-refutation","declaration_gid":"D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

At a = 4 the periods modulo two, three and six are 2, 6 and 6. Each length is the first positive return of the initial residue pair. The blocks are (0, 1), (0, 1, 1, 0, 2, 2), and (0, 1, 4, 3, 2, 5), giving zero counts 1, 2 and 1. This refutes the cell on the unrestricted reading. Theorem 4.27 requires both moduli to be odd when the coefficient is even.

## References

- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.claim`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result`
- Dependency: [D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation](BenfieldLippardPisanoInfiniteRangeRefutation.md)
