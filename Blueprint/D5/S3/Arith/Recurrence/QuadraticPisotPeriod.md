# Correction of the printed degree-two Pisot period bound

## Abstract

A concrete degree-two Pisot nonunit counterexample to the uniform eventual digit period bound.

Akiyama and Hichri, Beta expansion in Pisot power basis, arXiv:2612.46249v1, Section 2, Theorem 1 and Corollary 1, assert a uniform bounded period in degree two for the whole domain (1/q)Z[beta] intersect [0,1]. This module proves an unconditional counterexample at q=1. Their proof assigns integral powered-base Brunotte coordinates with unchanged q, a suborder error: beta^4=48beta-28, but the fixed valid seed beta-3=(beta^4-116)/48 is not in Z[beta^4] even though it belongs to Z[beta]. The analytic result does not refute the rational-input statements of the paper. The companion written proof extends to every quadratic Pisot nonunit and every fixed irrational field seed, and to every nonsquare-discriminant cubic Pisot with a fixed nonrational seed. Those generalizations are not claimed kernel-verified by this module.

**Definition 1.1 (Literal quadratic polynomial).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad`

*Formalization.* `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer polynomial X^2-4X+2 describes the concrete quadratic nonunit base.

**Theorem 1.2 (Monic quadratic).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_monic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_monic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal quadratic is monic.

**Theorem 1.3 (Exact rational degree).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its mapped rational polynomial has natural degree two.

**Theorem 1.4 (Rational irreducibility).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral root theorem makes any rational root an integer dividing two. Exact exclusion of all integers from minus two through two excludes rational roots and proves irreducibility.

**Theorem 1.5 (Evaluation of the quadratic).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal polynomial vanishes at any field root satisfying b^2=4b-2.

**Theorem 1.6 (Integer polynomial divisibility from a characteristic-zero root).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_dvd_of_eval_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_dvd_of_eval_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational irreducibility and monic polynomial divisibility reflection show that every integer polynomial evaluating to zero at a characteristic-zero root of the literal quadratic is divisible by it in Z[X].

**Definition 1.7 (Actual polynomial representative for the corrected seed).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadRemainder`

*Formalization.* `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial polynomial is X-3, corresponding to sqrt(2)-1 when beta=2+sqrt(2); each step multiplies by X^n and subtracts the actual integer digit.

**Theorem 1.8 (Actual greedy real remainder evaluation).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.eval_quad_greedy`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.eval_quad_greedy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluating the polynomial recurrence at real beta and using the actual greedy floor digits yields the genuine real remainder for base beta^n and seed beta-3 at every index.

**Theorem 1.9 (Exact remainder difference under a collided base).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_remainder_diff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_remainder_diff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two field evaluations of X^n agree, integer digits cancel from the difference of evaluated polynomial remainders and the difference scales exactly by the common base image at each step.

**Theorem 1.10 (Return obstruction at two distinct field roots).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A genuine real greedy remainder return at a real quadratic root forces each pair of distinct reductions of its base to have common image with t-th power one when that image is nonzero and equal on the two roots.

**Theorem 1.11 (Inert-prime return forces p to divide 2^t-1).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.inert_return_pow_two`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.inert_return_pow_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prime p>2 where two is nonsquare, form the actual field QuadraticAlgebra over ZMod p with generator omega satisfying omega squared=2. It has p^2 elements, omega is not Frobenius-fixed by root count, and omega^p=-omega. The roots 2+omega and 2-omega have equal p+1 powers two. The actual greedy return at base beta^(p+1) then entails p divides 2^t-1.

**Definition 1.12 (Odd factor product for Euclid construction).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct`

*Formalization.* `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The product over i in range L of 2i+3 contains every odd integer from three through 2L+1.

**Theorem 1.13 (Oddness of the finite product).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct_mod_two`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct_mod_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd factor product has residue one modulo two.

**Theorem 1.14 (Arbitrarily large inert primes at two).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.exists_large_inert_two_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.exists_large_inert_two_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every bound L, take P as the odd factor product at max(L,2), and N=2P^2+1. Then N is congruent to three modulo eight, so its quadratic character at two is negative. A prime factor p must therefore have character not one; it is odd, lies above L, and two is nonsquare modulo p. This is an exact Euclid argument using pinned quadratic reciprocity, not a Dirichlet assumption.

**Definition 1.15 (Concrete Pisot nonunit base).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta`

*Formalization.* `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Beta=2+sqrt(2); the corrected seed is beta-3=sqrt(2)-1.

**Theorem 1.16 (Exact real base range).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_range`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Beta lies strictly between three and four without numerical approximation.

**Theorem 1.17 (Actual quadratic root).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_root`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete base satisfies beta squared=4beta-2.

**Theorem 1.18 (Other complex conjugate strictly contracts).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_other_root_contracts`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_other_root_contracts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every other complex root of the literal quadratic equals 4-beta and has norm less than one.

**Theorem 1.19 (Every positive return exceeds any fixed bound along arbitrarily large powers).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_unbounded_returns`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_unbounded_returns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given M,N choose an inert prime p larger than both N and 2^M. At n=p+1, every genuine positive greedy remainder return t at any preperiod satisfies t>M, since p divides 2^t-1 and no positive t at most M can meet this divisibility.

**Theorem 1.20 (Akiyama–Hichri Corollary 1 is false).**

Lean statement: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_corollary1_refuted`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_corollary1_refuted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete base is a degree-two real algebraic integer greater than one, with all other complex minimal-polynomial roots norm less than one. The fixed seed beta-3 belongs to the integer subalgebra generated by beta and lies in [0,1]. The theorem negates uniform boundedness of eventual positive greedy digit periods at all sufficiently large base powers. It is a literal counterexample to the printed degree-two Corollary 1 and a strengthening of the already settled Conjecture 1, not a separate KPI. It consumes the already verified actual greedy process and periodic-digit implication from PlasticPisotPeriod.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.eval_quad_greedy`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.exists_large_inert_two_prime`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.inert_return_pow_two`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.oddProduct_mod_two`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadRemainder`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_collision`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_dvd_of_eval_zero`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_eval`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_monic`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_degree`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_rat_irreducible`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quad_remainder_diff`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_range`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadraticBeta_root`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_corollary1_refuted`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_other_root_contracts`
- Truth anchor: `D5/S3/Arith/Recurrence/QuadraticPisotPeriod.quadratic_unbounded_returns`
- Dependency: [D5/S3/Arith/Recurrence/PlasticPisotPeriod](PlasticPisotPeriod.md)
