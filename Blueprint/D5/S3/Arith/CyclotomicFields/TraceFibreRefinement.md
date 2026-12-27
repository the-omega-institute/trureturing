# Exact pair-transform fibres and arithmetic valuation rectangles

## Abstract

Trace fibre refinement: actual dyadic pair transform and finite valuation counts

**Definition 1.1 (Exact sum and difference equivalence with an inverse of two).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.sumDiffEquiv`

*Formalization.* `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.sumDiffEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In any commutative ring R, given c with 2c=1, the map (x,y) to (x−y,x+y) is an equivalence. Its inverse maps (A,B) to (c(A+B),c(B−A)); both inverse equations are proved. In particular this supports independence under an invertible pair transform at odd prime-power precision, conditional on the corresponding uniform finite input law.

**Theorem 1.2 (Exact same-parity image criterion modulo twice an integer).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_image`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary signed integers A, B and M, there are signed x,y with 2M dividing both x−y−A and x+y−B if and only if two divides A+B. The forward implication adds the divisibilities; the reverse implication uses the exact integer half of A+B and constructs both coordinates. This is an integer representative existence statement, including M=0, not yet a cardinality statement.

**Theorem 1.3 (Exact half-modulus pair fibre relation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For signed x,y,u,v,M, equality of both sum and difference modulo 2M is equivalent to equality of the difference modulo 2M together with equality of the first coordinate modulo M. Adding the two congruences and cancelling the factor two proves necessity, and subtraction proves sufficiency. This gives the precise half-modulus loss before counting actual finite fibres.

**Theorem 1.4 (Simultaneous half-modulus translation preserves both pair observations).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_half_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_half_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary signed x,y,M, translation of both inputs by M leaves their difference and sum congruent to the former values modulo 2M. Together with the exact half-modulus relation, this identifies the second candidate lift; the actual two-point count is proved below.

**Theorem 1.5 (Prime-product divisibility is an exact sum-of-valuations threshold).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.prime_product_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.prime_product_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural p,n,x,y, assume p prime and x,y nonzero. Then p^n divides xy exactly when n is at most the sum of the p-coordinates of the prime factorizations of x and y. The theorem uses multiplicativity of natural factorization; zero representatives are handled separately in the written tail law.

**Theorem 1.6 (Exact count of divisible representatives on a full finite power interval).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.divisible_representatives_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.divisible_representatives_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive natural p and natural h,k with k≤h, the number of z in Fin(p^h) whose natural value is divisible by p^k is exactly p^(h−k). Division by the positive power gives a bijection onto the complete target interval; this includes k=0 and k=h and does not require p prime.

**Theorem 1.7 (Exact common budget of all valuation-shell rectangles).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.valuation_shell_rect_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.valuation_shell_rect_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural p,h,n,j with j<n≤h, the product of the cardinal difference p^(h−j)−p^(h−j−1) and p^(h−(n−j)) is exactly (p−1)p^(2h−n−1). This arithmetic identity is valid with natural truncated subtraction and accounts for one rectangle in the written independent two-point depth calculation. It does not itself assert the full finite pair count or its normalized sum.

**Theorem 1.8 (Exact kernel of multiplication by two at positive binary precision).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_two_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_two_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural h and z in the actual finite ring ZMod(2^(h+1)), 2z=0 holds exactly when z is zero or the half-modulus residue 2^h. The proof cancels two in the natural representative condition and bounds the resulting quotient by two. No division by a nonunit in the residue ring is used.

**Theorem 1.9 (Every nonempty actual dyadic sum-and-difference fibre has exactly two points).**

Lean statement: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_actual_pair_fibre_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_actual_pair_fibre_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural h and fixed ordered residues u,v in ZMod(2^(h+1)), count all ordered pairs x of that same ring with x.1−x.2=u−v and x.1+x.2=u+v. The count is exactly two: the pair (u,v) and its simultaneous translation by the half-modulus residue 2^h. The two are distinct since that residue is nonzero, and the exact two-kernel theorem excludes all other pairs.

These statements formalize the arithmetic pair-transform and finite rectangle ingredients of the written fixed-golden trace-fibre refinement and two-point depth law. The odd-prime actual powered-subgroup assembly, actual trace-valuation coincidence at every prime, exact critical and regular fibre transition laws, the full normalized tail expression and its finite-to-finite comparison remain written-level claims; this module does not formalize those global orbit deductions, physical marked-carrier realization or Wall–Sun–Sun prime existence.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.divisible_representatives_card`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_actual_pair_fibre_card`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_fibre`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_half_shift`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_sum_diff_image`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.dyadic_two_kernel`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.prime_product_threshold`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.sumDiffEquiv`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/TraceFibreRefinement.valuation_shell_rect_budget`
