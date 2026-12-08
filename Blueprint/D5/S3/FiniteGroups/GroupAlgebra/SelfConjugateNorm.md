# Self-conjugate integral group-ring norms

## Abstract

A common Frobenius inversion power determines exact divisibility of integral norm coefficients.

**Theorem 1.1 (The exact ceiling threshold for signed coefficients).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/SelfConjugateNorm.norm_coeff_dvd_prime_pow_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/SelfConjugateNorm.norm_coeff_dvd_prime_pow_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q be any commutative group, p a prime and j a positive natural number. Suppose every g in Q satisfies g raised to p raised to j equals its inverse. For any finitely supported integral group-ring element T and any natural n, every coefficient of TT* is divisible by p raised to n if and only if every coefficient of T is divisible by p raised to (n plus one) divided by two, with natural division. The involution T* is precisely MonoidAlgebra.mapDomainRingHom over the integers applied to invMonoidHom: it inverts basis elements and fixes their integer coefficients. It is not a coefficient conjugation or an unspecified Star instance.

There is no finite-carrier, positivity, nonzero-support or positive-norm-exponent hypothesis. The zero element and empty support are included. At n equal to zero both divisibility conditions are automatic. For n equal to 2a the coefficient threshold is a, and for n equal to 2a plus one it is a plus one. The threshold is exact: T equal to p raised to the ceiling threshold times the identity basis element satisfies the norm condition and its identity coefficient is not divisible by the next power of the prime. This sharpness explanation is an integer calculation, rather than a separate retained theorem.

Reduce coefficients to the prime field. In the commutative modular group algebra, the j-fold Frobenius map agrees with coefficient-preserving inversion on scalars and basis elements, hence on the entire algebra. Writing r equal to p raised to j, this gives b raised to r equals b* and b raised to r squared equals b. If bb* is zero, then b raised to r plus one is zero; since r is at least two, b equals (b raised to r plus one) raised to r minus one times b and is zero. Consequently divisibility of the integral norm by p forces divisibility of every integral coefficient by p.

Coefficientwise integer division constructs a finitely supported U with T equal to pU. The norm then scales by p squared. Strong induction on n cancels these two powers in each integer coefficient and yields the ceiling threshold, including the separate n equal to one case. Conversely write T as p raised to the ceiling threshold times U; its norm has twice that exponent, which is at least n. This argument directly uses the pinned coefficient maps, iterated Frobenius, finite-support mapRange and integer cancellation APIs. It does not depend on the PGroup augmentation modules or assert a new coefficient-reduction-kernel theorem.

For a finite group one may establish the pointwise power hypothesis from the full group exponent. In the intended positive quotient Q equal to C28 times C2, the exponent is 28 and 3 cubed is 27, congruent to minus one modulo 28. Thus the theorem applies with p equal to three and j equal to three to an arbitrary symbolic integral T. The group order 56 is not the modulus, and replacing the full exponent by its prime-to-p part is not justified.

The intended relative-difference-set application uses the actual projection from C364 times C2 onto C28 times C2. Its kernel has order thirteen and meets the forbidden subgroup (91 C364) times C2 trivially. A hypothetical (91,8,81,9) relative difference set therefore projects to an integral multiplicity element B with nonnegative coefficients, coefficient sum 81 and norm 81 times the identity basis element plus 117 times the full quotient sum minus nine times the image-subgroup sum. Every norm coefficient is divisible by nine, so this theorem forces every coefficient of that same B to be divisible by three. Its identity norm coefficient is 189; the positive coefficient moment comparison would require at least three times 81, namely 243. The projection identities, positivity, moments, subgroup cardinalities and full RDS endpoint remain separate formal obligations; the norm theorem and its transient product-group application alone do not formalize that endpoint. Signed coefficients are allowed in the norm theorem, while signed fiber cancellation does not preserve the positive support mass needed for this application.

This is a repository derivation of the stated general signed ceiling law using known self-conjugacy machinery; no historical priority, new open-problem resolution or novelty of the RDS specialization is claimed. Arasu, Gordon and Zhang, New nonexistence results on circulant weighing matrices, DOI 10.1007/s12095-021-00492-0, arXiv 1908.08447v3, Section 2, provides the inspected self-conjugacy antecedent. Its printed group-order formulation with a prime-to-p modulus is not used as the statement of this theorem. Leung, Schmidt and Zhang, On the nonexistence of semi-regular relative difference sets, DOI 10.1016/j.jcta.2022.105674, Lemma 5.2 and Theorem 5.3 in the author final text, provides the inspected divisibility and positive moment mechanism under its own semiregular hypotheses. Those hypotheses are not silently transferred to the present parameters. Gordon, Cyclic relative difference sets and circulant weighing matrices, DOI 10.1007/s10801-026-01515-w, arXiv 2501.14924v2, gives cyclic construction and projection context. Cyclic (91,8,81,9) existence is compatible with the proposed obstruction in this different product group. The original Lander and Jungnickel sources and exact prior coverage of this product-group exclusion are not independently established here.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/SelfConjugateNorm.norm_coeff_dvd_prime_pow_iff`
