# Nathanson's Additive h-Basis Weak Inequality

## Abstract

A negative four-element set covers a longer initial segment than every nonnegative four-element set at h = 8.

**Definition 1.1 (The weak universal inequality).**

$$(claim) \Leftrightarrow (\forall h \in \mathbb{N},\; \forall k \in \mathbb{N},\; (2 \le h) \Rightarrow \left((2 \le k) \Rightarrow (\forall A \in \operatorname{Finset}\left(\mathbb{Z}\right),\; (\operatorname{card}\left(A\right) = k) \Rightarrow \left((\exists a \in \mathbb{Z},\; a \in A \land a < 0) \Rightarrow \left((0 \in \operatorname{nsmul}\left(h, A\right)) \Rightarrow (\operatorname{segmentLength}\left(h, A\right) \le \operatorname{nonnegativeMaximum}\left(h, k\right))\right)\right))\right))$$

*Formalization.* `D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.claim` (`✓ std3`).

*Citation.* Melvyn B. Nathanson (2026). *Problems in additive number theory, VII: The structure of additive h-bases for n*. URL: <https://arxiv.org/abs/2605.26425v3>.

*Commentary.*

Problem 12(1) on printed page 9 uses the weak inequality. The h-fold sumset uses exactly h summands, with repetitions. The hypothesis that 0 belongs to the sumset expresses the domain of the source definition of segmentLength. The maximum in nonnegativeMaximum ranges over finite sets of natural numbers.

**Theorem 1.2 (Strict excess at a negative four-set).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems in additive number theory, VII: The structure of additive h-bases for n*. URL: <https://arxiv.org/abs/2605.26425v3>.

*Commentary.*

The requester supplied this four-element signed set in issue 37961. Alter and Barnett, p. 209, report an earlier eleven-element example of Henrici whose pair sums reach 48, compared with 46 for nonnegative generators. Their Table 1 also gives the nonnegative endpoint 89 here. Challis, Table 700, lists the attaining denominations 1, 9 and 14.

At h = 8 and k = 4, A = {-4, 1, 13, 14} covers 0 through 99 and misses 100. Translating each generator by 4 translates the eightfold sumset by 32 and gives the nonnegative generators {0, 5, 17, 18}.

A nonnegative four-set covering 0 through 90 must be {0, 1, b, c} with 2 <= b < c. If b >= 10, it misses 9. Otherwise put t = 10 - b and g = 9 + (b - 1)t. With at most t copies of b and no copies of c the sum is at most 8 + (b - 1)t. With at least t + 1 copies of b it is at least (t + 1)b = g + 1. Thus c > g would make g missing. Since g <= 29, coverage through 90 forces c <= g.

The certificate starts with bit zero and extends the sumset once per summand by taking the union of the original bits and their shifts by each nonzero generator. The membership equivalence is proved by induction on the number of summands. Kernel reduction checks that all 148 pairs inside the bound miss some integer at most 90. The set {0, 1, 9, 14} covers 0 through 89. The endpoints are therefore 99 and 89, giving the strict excess in part (1).

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.claim`
- Truth anchor: `D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.result`
- Dependency: [D5/S3/Arith/Additive/NathansonProblem15](NathansonProblem15.md)
- Dependency: [D5/S3/Arith/NathansonAdditiveHBasisRefutation](../NathansonAdditiveHBasisRefutation.md)
