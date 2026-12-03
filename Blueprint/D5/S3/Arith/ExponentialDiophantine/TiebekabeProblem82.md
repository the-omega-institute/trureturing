# Tiebekabe's Problem 8.2

## Abstract

The integer solutions to the exponential equation in Tiebekabe's Problem 8.2.

**Theorem 1.1 (The unique positive solution with odd second exponent is (2, 3)).**

$$\forall a,y\in\mathbb{N}, 0<a \implies 0<y \implies Odd y \implies ((5:\mathbb{Q})^{a}=(3:\mathbb{Q})^{y}-(2:\mathbb{Q})^{(y:\mathbb{Z})-2} \iff a=2 \land y=3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ExponentialDiophantine/TiebekabeProblem82.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pagdame Tiebekabe (2026). *The Diophantine equation p^x + 6^y = z^(2n): a complete solution for half of the primes*. DOI: [10.48550/arXiv.2609.09214](https://doi.org/10.48550/arXiv.2609.09214). URL: <https://arxiv.org/pdf/2609.09214v1#page=12>.

*Commentary.*

The equation is over the rationals and the exponent of 2 is an integer. Multiplication by four gives an equivalent equation over the natural numbers. For y = 1 the cleared equation is impossible modulo four.

For odd y at least five the power of 2 vanishes modulo eight and the power of 3 has residue 3. Every power of 5 has residue 1 or 5, so equality fails. At y = 3 the right-hand side is 25, so injectivity of the powers of 5 gives a = 2. Substitution verifies the converse.

## References

- Truth anchor: `D5/S3/Arith/ExponentialDiophantine/TiebekabeProblem82.result`
