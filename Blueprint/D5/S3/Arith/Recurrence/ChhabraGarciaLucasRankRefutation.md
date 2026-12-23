# Lucas ranks and their exponents

## Abstract

A Lucas sequence with rank five at the prime five has rank exponent one.

**Definition 1.1 (The fundamental Lucas sequence).**

$$\operatorname{U}\left(P, Q, 0\right) = 0,\quad\operatorname{U}\left(P, Q, 1\right) = 1,\quad\operatorname{U}\left(P, Q, n + 2\right) = P \cdot \operatorname{U}\left(P, Q, n + 1\right) - Q \cdot \operatorname{U}\left(P, Q, n\right)$$

*Formalization.* `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.U` (`✓ std3`).

*Citation.* Arsh Chhabra and Stephan Ramon Garcia (2025). *Numerical semigroups from rational matrices III: Semigroups of matricial dimension two and a counterexample to the lonely element conjecture*. DOI: [10.48550/arXiv.2506.11554](https://doi.org/10.48550/arXiv.2506.11554). URL: <https://arxiv.org/abs/2506.11554v1>.

*Commentary.*

Equation (2.1) fixes these initial terms and recurrence for arbitrary integer parameters P and Q.

**Definition 1.2 (Rank of appearance).**

$$\operatorname{HasRank}\left(P, Q, p, n\right) \Leftrightarrow \left(\left(2 \le n \land p \mid \operatorname{U}\left(P, Q, n\right)\right) \land \left(\forall j \in \mathbb{N},\; \left(2 \le j \land p \mid \operatorname{U}\left(P, Q, j\right)\right) \Rightarrow n \le j\right)\right)$$

*Formalization.* `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.HasRank` (`✓ std3`).

*Citation.* Arsh Chhabra and Stephan Ramon Garcia (2025). *Numerical semigroups from rational matrices III: Semigroups of matricial dimension two and a counterexample to the lonely element conjecture*. DOI: [10.48550/arXiv.2506.11554](https://doi.org/10.48550/arXiv.2506.11554). URL: <https://arxiv.org/abs/2506.11554v1>.

*Commentary.*

Section 4 takes the least index at least two with a term divisible by the modulus.

**Definition 1.3 (The universal assertion in Problem 8.5).**

$$\operatorname{claim}\left(\right) \Leftrightarrow \left(\forall p \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land \left(1 \le n \land 1 \le k\right)\right) \Rightarrow \left(\exists P \in \mathbb{Z},\; \exists Q \in \mathbb{Z},\; \operatorname{HasRank}\left(P, Q, p, n\right) \land \left(\operatorname{U}\left(P, Q, n\right) \ne 0 \land \nu_{p}(\operatorname{U}\left(P, Q, n\right)) = k\right)\right)\right)$$

*Formalization.* `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.claim` (`✓ std3`).

*Citation.* Arsh Chhabra and Stephan Ramon Garcia (2025). *Numerical semigroups from rational matrices III: Semigroups of matricial dimension two and a counterexample to the lonely element conjecture*. DOI: [10.48550/arXiv.2506.11554](https://doi.org/10.48550/arXiv.2506.11554). URL: <https://arxiv.org/abs/2506.11554v1>.

*Commentary.*

Preprint Problem 8.5, published as journal Problem 24, asks for a finite rank exponent k at every prime p and every positive n and k. The nonzero condition implements the paper's convention that the valuation at zero is infinite.

**Theorem 1.4 (Failure at prime five and rank five).**

$$\neg \operatorname{claim}\left(\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arsh Chhabra and Stephan Ramon Garcia (2025). *Numerical semigroups from rational matrices III: Semigroups of matricial dimension two and a counterexample to the lonely element conjecture*. DOI: [10.48550/arXiv.2506.11554](https://doi.org/10.48550/arXiv.2506.11554). URL: <https://arxiv.org/abs/2506.11554v1>.

*Acknowledgement.* Nadir Murru and Carlo Sanna (2018). *On the k-regularity of the k-adic valuation of Lucas sequences*. DOI: [10.5802/jtnb.1025](https://doi.org/10.5802/jtnb.1025). URL: <https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1025/>.

*Commentary.*

Put S = P² + Q. The recurrence gives U₅ = S² − 5P²S + 5P⁴. Rank five implies 5 divides S and 5 does not divide P. The first two terms vanish modulo 25 and P⁴ is 1 modulo 5, so U₅ is 5 modulo 25. The sequence with P = 1 and Q = −1 attains rank five with fifth term 5.

## Prior valuation results

Murru and Sanna give rank p and valuation one in the nondegenerate case when p ≥ 5, p ∤ Q and p divides the discriminant (Theorem 1.5 and Lemma 2.7).

Carlo Sanna, The p-adic valuation of Lucas sequences (2016), Lemma 3.1, p. 121, gives νₚ(uₚ) = 1 for primes p ≥ 5 with p ∤ b and p ∣ Δ in his setting of coprime a, b and a nondegenerate Lucas sequence. Lemma 2.1(v) gives rank p. With a = P and b = −Q, the discriminant Δ is P² − 4Q, and the Fibonacci parameters satisfy these hypotheses.

Christian Ballot, The p-adic valuation of Lucas sequences when p is a special prime (2019), p. 267, gives rank exponent one for a regular prime p ≥ 5 dividing P² − 4Q. His sequence has Q ≠ 0 and regularity means p ∤ gcd(P,Q). At rank five the recurrence gives 5 ∤ P and 5 ∣ P² − 4Q, so 5 ∤ Q and the rule applies without global coprimality. The universal refutation and the attainable-rank example apply this prior theory. The direct Lean argument proves the exact residue modulo 25.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.HasRank`
- Truth anchor: `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.U`
- Truth anchor: `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.claim`
- Truth anchor: `D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation.result`
