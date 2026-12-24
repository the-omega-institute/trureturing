# Kohen's constant-term cutoff conjecture

## Abstract

An integer Laurent polynomial of degree three refutes Kohen's constant-term cutoff.

**Definition 1.1 (Largest absolute exponent).**

$$\forall P \in LaurentPolynomial\left(\mathbb{Z}\right),\; degree\left(P\right) = sup\left(support\left(coeff\left(P\right)\right), Int.natAbs\right)$$

*Formalization.* `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.degree` (`✓ std3`).

*Citation.* Nadav Kohen (2026). *A Linear Representation for Constant Term Sequences mod p^a with Applications to Uniform Recurrence*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf>.

*Commentary.*

Section 1.1, p. 3, says that “deg Q denotes the largest absolute value of any exponent on any single variable in Q”. In one variable, degree takes the finite supremum of the natural absolute values of the integer exponents with nonzero coefficient. The empty support has supremum zero.

**Definition 1.2 (Integer constant terms).**

$$\forall P \in LaurentPolynomial\left(\mathbb{Z}\right),\; \forall n \in \mathbb{N},\; constantTerm\left(P, n\right) = coeff\left(P^{n}, 0\right)$$

*Formalization.* `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.constantTerm` (`✓ std3`).

*Citation.* Nadav Kohen (2026). *A Linear Representation for Constant Term Sequences mod p^a with Applications to Uniform Recurrence*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf>.

*Commentary.*

Section 1.1, p. 3, calls ct[Q] “the constant term of Q”. For Q=Pⁿ, this is the integer coefficient at exponent zero of the Laurent power. The natural index n may be zero.

**Definition 1.3 (The full univariate conjecture).**

$$claim \Leftrightarrow \left(\forall P \in LaurentPolynomial\left(\mathbb{Z}\right),\; \forall p \in \mathbb{N},\; Nat.Prime\left(p\right) \Rightarrow \left(\left(\exists n \in \mathbb{N},\; (p : \mathbb{Z}) \mid constantTerm\left(P, n\right)\right) \Rightarrow \left(\exists m \in \mathbb{N},\; m < p^{degree\left(P\right)} \land (p : \mathbb{Z}) \mid constantTerm\left(P, m\right)\right)\right)\right)$$

*Formalization.* `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.claim` (`✓ std3`).

*Citation.* Nadav Kohen (2026). *A Linear Representation for Constant Term Sequences mod p^a with Applications to Uniform Recurrence*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf>.

*Commentary.*

Conjecture 13, p. 9, states “Proposition 12 holds for $B_{P,p} = p^{deg\left(P\right)}$ when $P$ has one variable ($r = 1$).”

ArXiv v1 gives the same statement as Conjecture 1 with Proposition 6. The implication quantifies over every one-variable integer Laurent polynomial and every natural prime. Both indices are natural, the cutoff is strict, and divisibility uses the integer image of the prime.

**Theorem 1.4 (The conjectured cutoff fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kohen-2026-constant-term-cutoff-conjecture-13` (refuted) by `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kohen-2026-constant-term-cutoff-conjecture-13","declaration_gid":"D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nadav Kohen (2026). *A Linear Representation for Constant Term Sequences mod p^a with Applications to Uniform Recurrence*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf>.

*Commentary.*

Take P=X⁻²+1+X³ and p=2. The support has exponents −2, 0 and 3, so the degree is three and the strict cutoff is eight. Write S=1+X²+X⁵. Since P=X⁻²S, the coefficient of exponent zero in Pⁿ is the coefficient of exponent 2n in Sⁿ. Multiplication by S gives each row of integer coefficients by adding the preceding row at offsets zero, two and five, with negative indices contributing zero. The constant terms at indices zero through seven are 1, 1, 1, 1, 1, 11, 61 and 211, all odd. At index fifteen the constant term is 665666=2·332833. This gives the premise and contradicts the required existence of an index below eight.

## References

- Truth anchor: `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.claim`
- Truth anchor: `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.constantTerm`
- Truth anchor: `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.degree`
- Truth anchor: `D5/S3/ArithUnits/KohenConstantTermCutoffRefutation.result`
