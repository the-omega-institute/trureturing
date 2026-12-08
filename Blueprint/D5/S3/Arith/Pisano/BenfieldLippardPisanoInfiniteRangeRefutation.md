# A Finite Range of Pisano Zero Counts Outside the Printed Cases

## Abstract

The (3, 4)-Fibonacci sequence has at most two zeros in any least eventual period modulo any integer greater than one, refuting Conjecture 5.3(vi).

**Definition 1.1 (The integer recurrence).**

$$\forall a \in \mathbb{Z}, b \in \mathbb{Z},\; \operatorname{fib}\left(a, b, 0\right) = 0 \land \left(\operatorname{fib}\left(a, b, 1\right) = 1 \land (\forall n \in \mathbb{N},\; \operatorname{fib}\left(a, b, n + 2\right) = a \cdot \operatorname{fib}\left(a, b, n + 1\right) + b \cdot \operatorname{fib}\left(a, b, n\right))\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.fib` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

Page 14 sets the initial values to zero and one. Each subsequent term is a times the preceding term plus b times the term before it.

**Definition 1.2 (A period on a tail).**

$$\forall a \in \mathbb{Z}, b \in \mathbb{Z}, m \in \mathbb{N}, s \in \mathbb{N}, p \in \mathbb{N},\; \operatorname{TailPeriod}\left(a, b, m, s, p\right) \Leftrightarrow (\forall n \in \mathbb{N},\; s \le n \Rightarrow \operatorname{fib}\left(a, b, n + p\right) \equiv \operatorname{fib}\left(a, b, n\right) \pmod{m})$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.TailPeriod` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The shift p is a period from index s onward if shifting any index at or after s by p preserves the residue modulo m.

**Definition 1.3 (The least eventual period).**

$$\forall a \in \mathbb{Z}, b \in \mathbb{Z}, m \in \mathbb{N}, p \in \mathbb{N},\; \operatorname{IsLeastEventualPeriod}\left(a, b, m, p\right) \Leftrightarrow (0 < p \land \left((\exists s \in \mathbb{N},\; \operatorname{TailPeriod}\left(a, b, m, s, p\right)) \land (\forall q \in \mathbb{N},\; 0 < q \Rightarrow \left((\exists s \in \mathbb{N},\; \operatorname{TailPeriod}\left(a, b, m, s, q\right)) \Rightarrow p \le q\right))\right))$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.IsLeastEventualPeriod` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The period p is positive and works from some start. Its length is at most every other positive shift that works from any start. This makes the shortest-period convention on page 1 explicit for eventual tails.

**Definition 1.4 (The number of zeros in the period block).**

$$\forall a \in \mathbb{Z}, b \in \mathbb{Z}, m \in \mathbb{N}, s \in \mathbb{N}, p \in \mathbb{N},\; \operatorname{zeroCount}\left(a, b, m, s, p\right) = \operatorname{card}\left(\{n \in \operatorname{Ico}\left(s, s + p\right) \mid \operatorname{fib}\left(a, b, n\right) \equiv 0 \pmod{m}\}\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.zeroCount` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The count includes the index s and excludes s + p. An empty set of zero indices gives count zero, as stipulated on page 15. For a valid tail start and a least eventual period, moving the start later rotates the block of residues and preserves the count.

**Definition 1.5 (The pairs covered by clause (vi)).**

$$\forall a \in \mathbb{Z}, b \in \mathbb{Z},\; \operatorname{OutsidePrintedCases}\left(a, b\right) \Leftrightarrow \left(\neg ((a, b) \in \left\{(0, 1), (1, 0), (-1, -1), (-2, -1), (2, -1)\right\} \lor \left((a, b) \in \left\{(-1, 0), (1, -1), (0, -1)\right\} \lor \left((b = 1 \land a \ne 0) \lor \left((b = -1 \land \left(\neg a \in \left\{-2, -1, 0, 1, 2\right\}\right)) \lor (b \ne 1 \land \left(b \ne -1 \land \left|a\right| - \left|b\right| = 1\right))\right)\right)\right))\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.OutsidePrintedCases` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The exclusions are the cases (i) through (v) on page 15. The second set of pairs is covered by (i) when m equals two and by (ii) when m exceeds two. Case (v) uses the signed difference of the two absolute values.

**Definition 1.6 (Conjecture 5.3(vi)).**

$$claim \Leftrightarrow (\forall a \in \mathbb{Z}, b \in \mathbb{Z},\; \operatorname{OutsidePrintedCases}\left(a, b\right) \Rightarrow \left(\forall B \in \mathbb{N},\; \exists m \in \mathbb{N}, s \in \mathbb{N}, p \in \mathbb{N},\; 1 < m \land \left(\operatorname{IsLeastEventualPeriod}\left(a, b, m, p\right) \land \left(\operatorname{TailPeriod}\left(a, b, m, s, p\right) \land B < \operatorname{zeroCount}\left(a, b, m, s, p\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.claim` (`✓ std3`).

*Citation.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

For each fixed integer pair outside the printed cases and every natural bound B, there must be a modulus greater than one whose least eventual period has more than B zeros. Unboundedness expresses infinitude of a set of natural numbers.

**Theorem 1.7 (The uniform bound at (3, 4)).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/benfield-lippard-2025-pisano-infinite-range` (refuted) by `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benfield-lippard-2025-pisano-infinite-range","declaration_gid":"D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

At (a, b) = (3, 4) the signed difference is minus one, and none of the other printed cases applies. For even m, every term after the initial zero is odd, and a repeating tail cannot start at the initial zero. For odd m, the identity 5 F(n) = 4^n - (-1)^n forces every zero index to be a multiple of the multiplicative order z of -4 modulo 5m. The shift 2z is a period from index zero, so the least eventual period has length at most 2z. Every such block contains at most two multiples of z. The modulus 5m permits integer cancellation of the factor 5, including when 5 divides m. The bound B = 2 refutes the claim.

## References

- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.IsLeastEventualPeriod`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.OutsidePrintedCases`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.TailPeriod`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.claim`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.fib`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.result`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.zeroCount`
