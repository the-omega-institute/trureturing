# The modular obstruction to bounded periods in Pisot power bases

## Abstract

A complete real Pisot power-basis eventual digit-period refutation.

Akiyama and Hichri, Beta expansion in Pisot power basis, arXiv:2612.46249v1, December 30, 2026, Introduction Conjecture 1, asks for a uniform bound on eventual periods in large powers of a Pisot base. The literal integer polynomial X^3-X-1 and the initial polynomial X-1 are the carriers of a counterexample at the plastic number. This module establishes the exact modular obstruction and its connection to an actual real greedy remainder return at the plastic root. The native module also supplies the explicit resultant bound excluding every prescribed finite range of positive periods. The native module now constructs arbitrarily large relevant characteristics with prime-field roots, constructs the actual quadratic extensions, and proves the unconditional failure of a uniform positive-return bound for a real root in (1,2). The final native endpoints prove the Pisot conjugate contraction property, the implication from eventual digit equality to actual real remainder return, and the degree-three algebraic-integer and fixed-seed domain. Together these unconditionally refute Conjecture 1 at denominator q=1.

**Definition 1.1 (Literal plastic cubic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer polynomial is X^3-X-1, not a free abstract cubic.

**Definition 1.2 (Literal polynomial digit recurrence).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At zero it is X-1. Each step multiplies by X^n and subtracts the next integer digit as a constant polynomial. Any integer digits are allowed, hence the recurrence can receive greedy digits without assuming periodicity.

**Definition 1.3 (Polynomial reduction into a field).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer coefficient evaluation is the actual ring homomorphism into a field at the given field element.

**Theorem 1.4 (Evaluation at the polynomial variable).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_X`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_X` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The evaluation ring homomorphism sends X to its specified field element.

**Theorem 1.5 (Evaluation of integer digits).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_C`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_C` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A constant integer polynomial evaluates to that integer cast into the field.

**Theorem 1.6 (Evaluation of the actual cubic at a cubic root).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_plastic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_plastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A field element b satisfying b^3=b+1 makes the plastic polynomial evaluate to zero.

**Theorem 1.7 (Product identity from distinct plastic roots).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_product`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two distinct roots b,c themselves force -(b+c) times b times c to equal one. No Vieta product premise is assumed.

**Theorem 1.8 (Exact cancellation of integer digits under a base collision).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the two field images of X^n agree, the difference of the actual evaluated remainders after s steps equals their common image to the power s times b-c. Every digit cancels, regardless of its integer value.

**Theorem 1.9 (A return modulo the literal cubic forces a period multiple).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.collision_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.collision_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct cubic roots with common nonzero base image, if the actual remainder difference between preperiod s and time s+t is divisible by the plastic cubic in Z[X], then the multiplicative order of that common base divides t. This directly applies to a return in Z[X]/(X^3-X-1); it imposes no condition that the preperiod is zero.

**Theorem 1.10 (Two Frobenius-swapped plastic roots force the third-root order).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.frobenius_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.frobenius_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When b^p=c and c^p=b, both roots evaluate X^(p+1) to their product. The actual cubic identity makes this product inverse to -(b+c), so its order condition transfers to the fixed third root. The assumed polynomial return, not a prior order conclusion, is the only period hypothesis.

**Theorem 1.11 (Quadratic finite-field period obstruction).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.quadratic_frobenius_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.quadratic_frobenius_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite field of cardinality p^2 and exponential characteristic p, a plastic-cubic root b with b unequal to b^p automatically yields the second cubic root and the Frobenius return. For every integer digit sequence and every modular remainder return at s+t over s, the order of -(b+b^p) divides t. The pinned finite-field cardinality exponent theorem supplies the second Frobenius cycle; no separate root or swap premises remain.

This is the modular core of the written refutation. The next theorems prove the rational irreducibility and real greedy return bridge; the later native quadratic algebra supplies the field construction, and the native resultant lemmas prove the exact finite order exclusion.

**Theorem 1.12 (The actual cubic is monic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_monic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_monic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The leading coefficient of the literal polynomial X^3-X-1 is one, as used in the integer root theorem and the monic polynomial divisibility reflection.

**Theorem 1.13 (Rational degree is exactly three).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_natDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_natDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational coefficient image of the literal integer cubic has natural degree three.

**Theorem 1.14 (Rational irreducibility of the plastic cubic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rational root of the monic integer cubic would be an integer dividing its constant coefficient minus one. The only possibilities are one and minus one; neither evaluates to zero. A cubic without rational roots is irreducible over the rationals.

**Theorem 1.15 (Vanishing at a characteristic-zero plastic root implies integer divisibility).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_dvd_of_eval_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_dvd_of_eval_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a field algebra over the rationals, every integer polynomial evaluating to zero at a root of the actual plastic cubic is divisible by the cubic over the integers. Rational irreducibility gives divisibility over the rationals; the monic division reflection brings the divisor relation back to Z[X]. This is the missing bridge from real remainder equality to an integer-polynomial modular return.

**Definition 1.16 (Actual real greedy remainder recurrence).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The real remainder begins at the given seed. Each step multiplies by the real base and subtracts the floor of that product (an integer). This is the genuine greedy beta-expansion step, not a surrogate sequence.

**Definition 1.17 (Actual integer greedy digit).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyDigit`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyDigit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The digit at index s is the floor of base times the s-th real remainder.

**Theorem 1.18 (Exact native bridge to the genuine real greedy remainder).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.eval_greedyRemainder`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.eval_greedyRemainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real beta and natural n,s, evaluating the actual integer polynomial remainder with the actual greedy digits for base beta^n and seed beta-1 equals the genuine greedy real remainder at s.

**Theorem 1.19 (A genuine real greedy return at the plastic root forces a finite-field order divisor).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.real_greedy_return_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.real_greedy_return_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a real beta satisfy beta^3=beta+1, and use the genuine real greedy expansion with base beta^(p+1) and seed beta-1. In a finite field of exponential characteristic p and cardinality p^2, take a root b of the same cubic such that b differs from b^p. For any preperiod s and return t, equality of the actual real greedy remainders at s+t and s forces the multiplicative order of -(b+b^p) to divide t. No polynomial-return assumption, pure periodicity, rational irreducibility assumption, or Frobenius-pair assumption occurs in the resulting endpoint.

This is an actual real-to-finite-field bridge for the specified source conjecture. Establishing an actual real Pisot root and eventual periodicity and the transposition splitting primes are still separate mathematical obligations at the Lean level; the following native resultant lemmas establish an explicit bound excluding all short returns. The companion written proof completes them. The native theorem is not represented as the full unconditional conjecture refutation.

**Definition 1.20 (Exact integer resultant obstruction).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For exponent t, the obstruction is the actual Sylvester resultant of X^3-X-1 and X^t-1 with degrees 3,t, an integer.

**Theorem 1.21 (Exact integer polynomial degree).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_natDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_natDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual plastic polynomial over the integers has natural degree three.

**Theorem 1.22 (Every positive exponent yields a nonzero resultant).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real root beta of the plastic cubic with beta greater than one, and every nonzero natural t, the integer resultant is nonzero. A common factor over the rationals would force the irreducible cubic to divide X^t-1; evaluation at beta would then contradict beta^t>1. The field resultant theorem and integer-to-rational mapping complete the calculation.

**Theorem 1.23 (Characteristic divides the resultant for a small root power).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.char_dvd_periodObstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.char_dvd_periodObstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a field of characteristic p contains a root a of the actual cubic with a^t=1, then the integer p divides the actual integer resultant at exponent t. This consumes the Sylvester Bezout identity with literal polynomials and integer coefficients, evaluated at the specified field element.

**Definition 1.24 (Finite exclusion bound for positive periods).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodExclusionBound`

*Formalization.* `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodExclusionBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bound at M is the finite sum over t=1 through M of the natural absolute values of the exact integer resultants.

**Theorem 1.25 (No bounded positive root power at a larger characteristic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_period_power`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_period_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real cubic root beta greater than one, if p exceeds the explicit finite exclusion bound at M, a field root of the same cubic cannot have a positive power t at most M equal to one. Integer divisibility by p and nonzero absolute value would force p to be at most the corresponding term in the bound.

**Theorem 1.26 (The third root satisfies the literal cubic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_root`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct roots b,c of the actual plastic cubic force -(b+c) to satisfy the cubic, using the already proved product identity. The proof works over fields of any characteristic.

**Theorem 1.27 (Every positive real greedy return exceeds M at large transposition characteristic).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_real_greedy_return`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_real_greedy_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let beta be a real root of the plastic cubic with beta greater than one. In a finite field of prime characteristic p and cardinality p^2, let b be a root of that cubic unequal to b^p. If p exceeds the explicit sum of absolute resultants at M, every genuine positive return of the real greedy remainder for base beta^(p+1) and seed beta-1 has t greater than M, regardless of preperiod s. This exact theorem closes the finite arithmetic exclusion uniformly over all t at most M: it is not a finite search over periods or primes.

The following native Euclid theorem establishes arbitrarily large primes with nonsquare discriminant. The following native theorems construct those fields at root-carrying primes and obtain a real root and unconditional failure of the uniform return bound. The final native endpoints certify the source's Pisot conjugate property and eventual digit-period obstruction.

**Theorem 1.28 (Euclidean construction of arbitrarily large primes nonsquare modulo 23).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_nonsquare23`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_nonsquare23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural L there exists a prime p>L that is nonsquare modulo 23. Set N=46 L! minus one. It is congruent to minus one modulo 23, a nonsquare. If every prime factor of N were square modulo 23 then their product would be square. Therefore some prime factor is nonsquare. It cannot be at most L, since such a prime divides L! and cannot divide 46 L! minus one. This is a direct Euclid argument, not a use of an unproved prime-distribution premise.

**Theorem 1.29 (Arbitrarily large primes with nonsquare discriminant minus 23).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_discriminant_nonsquare`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_discriminant_nonsquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural bound L the native Euclid argument with max(L,23) produces a prime p>L, with p odd and not 23. Pinned quadratic reciprocity and the sign at minus one give equality of Legendre symbols (-23/p) and (p/23), so minus 23 is nonsquare in the actual prime field ZMod p. This closes prime infinitude without Dirichlet or Chebotarev. The subsequent native theorems strengthen this to primes carrying an actual root and construct the required quadratic extension.

**Theorem 1.30 (Euclidean cubic-value primes with an actual prime-field root).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_nonsquare23`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_nonsquare23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take A=46 L! and N=A^3-A-1. For every natural L, N is minus one modulo 23 and not divisible by any prime at most L. Its prime factors cannot all be squares modulo 23, so there is a prime p>L nonsquare modulo 23 for which the residue of A is an actual root of the cubic. This is stronger than a general infinitude statement.

**Theorem 1.31 (Large prime-field plastic roots with a nonsquare cubic discriminant).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_discriminant_nonsquare`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_discriminant_nonsquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Quadratic reciprocity converts the preceding root-carrying primes nonsquare modulo 23 into primes where minus 23 is nonsquare. The prime is greater than both the supplied bound and 23, and an actual root in ZMod p is supplied.

**Theorem 1.32 (Nonsquare discriminant of the actual quadratic cofactor).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.cofactor_discr_nonsquare`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.cofactor_discr_nonsquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a root a of the actual cubic, the discriminant of X^2+aX+(a^2-1) is 4-3a^2. Multiplying it by (3a^2-1)^2 gives minus 23 exactly. If minus 23 is nonsquare then this quadratic cofactor discriminant is also nonsquare.

**Theorem 1.33 (Actual quadratic field construction from the prime-field plastic root).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.prime_root_no_small_greedy_return`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.prime_root_no_small_greedy_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given prime p>23 and an actual prime-field root a with minus 23 nonsquare, form the pinned quadratic algebra over ZMod p with parameters 1-a^2 and -a. Its discriminant is nonsquare and two is nonzero, so the actual algebra is a field of cardinality p^2. Its distinguished root omega satisfies the plastic cubic. If omega were fixed by p-th powering, every element of the quadratic algebra would be fixed, but the nonzero polynomial X^p-X cannot have p^2 roots. Therefore its root is nonfixed, supplying all premises of the actual real return exclusion. This proves the required finite-field construction without assuming splitting-field factorization or Frobenius permutation classification.

**Theorem 1.34 (Unbounded real positive return lengths at arbitrarily large power bases).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.unbounded_real_greedy_returns`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.unbounded_real_greedy_returns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real root beta>1 of the literal plastic cubic and every pair of natural bounds M,N, there exists n>N such that every actual positive greedy remainder return at base beta^n, starting at beta-1 and allowing any preperiod, has length greater than M. The witness power is p+1 for a prime p exceeding both N and the explicit finite-resultant bound at M. No splitting-prime existence, discriminant, field construction, or period hypothesis remains.

**Theorem 1.35 (Existence of the real plastic root in the open interval (1,2)).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_plastic_real_root`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_plastic_real_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The continuous real cubic X^3-X-1 has opposite signs at one and two; the intermediate value theorem supplies a root strictly between them.

**Theorem 1.36 (Concrete unconditional failure of a uniform positive-return bound).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_no_uniform_real_greedy_return`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_no_uniform_real_greedy_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exists a real root beta in (1,2) with beta^3=beta+1 for which there are no natural M,N such that for every base exponent n≥N there is a preperiod s and a positive return t≤M of the actual beta^n greedy remainder process starting at beta-1. This is an unconditional negation of the bounded-return formulation. The later native endpoints certify the Pisot conjugate classification and the implication from eventual digit periodicity to actual greedy return, thus translating the unconditional obstruction to the source's exact digit-period claim.

**Theorem 1.37 (Every other complex conjugate root lies strictly within the unit disk).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_other_root_norm_lt_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_other_root_norm_lt_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the actual real cubic root beta>1, any other complex cubic root z satisfies the quadratic cofactor relation z^2+beta z+beta^2-1=0. The real cubic equation gives beta>6/5 and makes the quadratic discriminant negative. The imaginary part of z is nonzero and the real part is -beta/2; the squared modulus equals beta^2-1, which is strictly less than one because beta times (beta^2-1) equals one. This is the contraction part of the actual Pisot property, without numerical root approximations.

**Theorem 1.38 (All actual greedy real remainders remain in the half-open unit interval).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting at any real seed in [0,1), at time zero the assertion holds, and every later remainder is the fractional part of base times the preceding remainder. Its value is between zero inclusive and one exclusive by the floor inequalities.

**Theorem 1.39 (Eventual equality of greedy digit tails forces the actual remainder return).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodic_digits_return`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodic_digits_return` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real base B>1 and seed in [0,1), if the digit sequences starting at s and s+t agree at every subsequent index, the remainder differences at those starting indices scale by B^k after k steps. Both remainders always lie in [0,1), so their differences are bounded in absolute value by one. An initial nonzero difference would be unbounded under multiplication by B^k. Therefore the remainders at indices s and s+t are equal. This proves the exact implication required by the source eventual-period notion with arbitrary preperiod, no assumption of pure periodicity.

**Theorem 1.40 (Concrete real Pisot power-basis eventual digit-period refutation).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_power_digit_period_refutation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_power_digit_period_refutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exists a real root beta in (1,2) of X^3-X-1 such that every other complex root has modulus less than one and there do not exist uniform natural bounds M,N with every base power n≥N admitting a positive eventual greedy digit period at most M for the fixed seed beta-1. The proof consumes the exact real greedy return obstruction, the actual root and contraction lemmas, and the digit-tail implication.

**Theorem 1.41 (Akiyama–Hichri Conjecture 1 is false at denominator one).**

Lean statement: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_conjecture1_refuted`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_conjecture1_refuted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem exhibits a real algebraic integer beta>1 whose rational minimal polynomial has degree three and whose remaining complex conjugates all have modulus less than one, i.e. an actual Pisot number. Its fixed seed beta-1 belongs to the integer subalgebra generated by beta and lies in [0,1], so q=1. It negates the existence of natural bounds M,N such that for every n≥N the actual greedy base-beta^n digit expansion of that seed has some positive eventual period at most M, with arbitrary preperiod. This is the source domain and uniform period quantifier, and it is false by the concrete witness. The bound is refuted for a fixed beta and a fixed seed, stronger than needed. No unproved splitting-field, prime-distribution, resultant, real-embedding, conjugate, or digit/remainder assumption remains.

The original paper states the established eventual periodicity theorem for Pisot-field elements. This endpoint does not separately reprove that general theorem; it directly negates the uniform existence of bounded positive periods, which is the conjecture's consequence, and thus resolves it independently of needing a general periodicity theorem. The companion written proof also supplies an explicit bounded-embedding argument for eventual periodicity of this fixed seed.

## References

- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.char_dvd_periodObstruction`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.cofactor_discr_nonsquare`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.collision_period`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_C`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_X`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.evalAt_plastic`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.eval_greedyRemainder`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_discriminant_nonsquare`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_nonsquare23`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_discriminant_nonsquare`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_large_prime_root_nonsquare23`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_no_uniform_real_greedy_return`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.exists_plastic_real_root`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.frobenius_period`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyDigit`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.greedyRemainder_interval`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_period_power`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.no_small_real_greedy_return`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodExclusionBound`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodObstruction_ne_zero`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.periodic_digits_return`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_conjecture1_refuted`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.pisot_power_digit_period_refutation`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_dvd_of_eval_zero`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_monic`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_natDegree`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_other_root_norm_lt_one`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_irreducible`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_rat_natDegree`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_product`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.plastic_third_root`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.prime_root_no_small_greedy_return`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.quadratic_frobenius_period`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.real_greedy_return_period`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.remainder_difference`
- Truth anchor: `D5/S3/Arith/Recurrence/PlasticPisotPeriod.unbounded_real_greedy_returns`
