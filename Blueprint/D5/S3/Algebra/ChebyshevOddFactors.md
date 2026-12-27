# Square factors of odd Chebyshev polynomials

## Abstract

Over every commutative ring, an odd Chebyshev polynomial plus or minus one is a linear factor times a square.

T(n, x) and U(n, x) are the values at x of the Chebyshev polynomials of the first and second kind of degree n, with U(−1, x) = 0. The value x lies in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Every odd degree).**

$${(\forall x, m, \operatorname{T}\left(2 \cdot m + 1, x\right) + 1 = {(x + 1)} \cdot {(\operatorname{U}\left(m, x\right) - \operatorname{U}\left(m - 1, x\right))}^{2} \land \operatorname{T}\left(2 \cdot m + 1, x\right) - 1 = {(x - 1)} \cdot {(\operatorname{U}\left(m, x\right) + \operatorname{U}\left(m - 1, x\right))}^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ChebyshevOddFactors.odd_square_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Chebyshev.T_odd_add_one together with Omega.Chebyshev.T_odd_sub_one.

**Theorem 1.2 (Degree five).**

$${(\forall x, \operatorname{T}\left(5, x\right) + 1 = {(x + 1)} \cdot {(4 \cdot x^{2} - 2 \cdot x - 1)}^{2} \land \operatorname{T}\left(5, x\right) - 1 = {(x - 1)} \cdot {(4 \cdot x^{2} + 2 \cdot x - 1)}^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ChebyshevOddFactors.fifth_square_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the case m = 2 with the polynomials of the second kind written out.

This is Omega.Chebyshev.T_five_add_one together with Omega.Chebyshev.T_five_sub_one.

## References

- Truth anchor: `D5/S3/Algebra/ChebyshevOddFactors.fifth_square_factors`
- Truth anchor: `D5/S3/Algebra/ChebyshevOddFactors.odd_square_factors`
