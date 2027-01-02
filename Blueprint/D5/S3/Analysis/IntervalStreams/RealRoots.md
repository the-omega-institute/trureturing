# All real roots of a rational polynomial

## Abstract

A computed list of rational intervals isolates all real roots of a nonzero rational polynomial, with their number, their multiplicities, the factorization of the polynomial by these multiplicities, a distance between the roots and their elementary symmetric functions.

A polynomial p is a finite list of rational coefficients, constant coefficient first. A real number is a sequence of rational intervals x(k) that are ordered, nested and at most 2^-k wide. Two real numbers are equal when x(k) and y(k) meet at every level k, and x = y is used in this sense. A rational number stands for the constant sequence. isRoot(p, x) says that the value of p at the real number x is zero.

list(p) is a list of intervals computed from the coefficients of p, and root(p, I) is the real number found by bisection in the interval I. Bisection looks for the sign change of the separable part of p.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (All real roots of a polynomial).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(\left(\operatorname{ascending}\left(\operatorname{list}\left(p\right)\right) \land {(\forall I, \operatorname{in}\left(I, \operatorname{list}\left(p\right)\right) \Rightarrow \left(\left(\left(\operatorname{lower}\left(I\right) < \operatorname{upper}\left(I\right) \land \operatorname{isRoot}\left(p, \operatorname{root}\left(p, I\right)\right)\right) \land \operatorname{within}\left(\operatorname{root}\left(p, I\right), I\right)\right) \land {(\forall x, \left(\operatorname{isRoot}\left(p, x\right) \land \operatorname{meets}\left(x, I\right)\right) \Rightarrow x = \operatorname{root}\left(p, I\right))}\right))}\right) \land {(\forall x, \operatorname{isRoot}\left(p, x\right) \Rightarrow {(\exists I, \left(\operatorname{in}\left(I, \operatorname{list}\left(p\right)\right) \land x = \operatorname{root}\left(p, I\right)\right) \land {(\forall J, \left(\operatorname{in}\left(J, \operatorname{list}\left(p\right)\right) \land x = \operatorname{root}\left(p, J\right)\right) \Rightarrow J = I)})})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.all_real_roots_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

ascending says that each interval lies strictly to the left of all later ones, and meets(x, I) that every interval of x meets I. Multiple roots are found as well.

This is Omega.RatioPolynomial.realRoots_spec.

**Theorem 1.2 (Where the signs change).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(\left(\operatorname{divides}\left(\operatorname{sep}\left(p\right), p\right) \land {(\forall x, \operatorname{isRoot}\left(\operatorname{sep}\left(p\right), x\right) \Leftrightarrow \operatorname{isRoot}\left(p, x\right))}\right) \land {(\forall I, \operatorname{in}\left(I, \operatorname{list}\left(p\right)\right) \Rightarrow \left(\left(\operatorname{inside}\left(I, \operatorname{interval}\left(-\operatorname{bound}\left(\operatorname{sep}\left(p\right)\right), \operatorname{bound}\left(\operatorname{sep}\left(p\right)\right)\right)\right) \land \operatorname{lower}\left(I\right) < \operatorname{upper}\left(I\right)\right) \land \operatorname{strictChange}\left(\operatorname{sep}\left(p\right), I\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.sign_changes_of_separable_part` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

sep(p) is the separable part of p, the quotient of p by the greatest common divisor of p and its derivative. bound(q) is the bound of Cauchy for the roots of q, and strictChange(q, I) says that q has nonzero values of opposite signs at the ends of I. The polynomial p itself need not change its sign there.

These are Omega.RatioPolynomial.separablePart_divides, isRoot_separablePart_iff and realRoots_change.

**Theorem 1.3 (The number of real roots).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(\left(\left({(\forall X, \operatorname{allRootsOnce}\left(p, X\right) \Rightarrow \operatorname{length}\left(X\right) = \operatorname{length}\left(\operatorname{list}\left(p\right)\right))} \land {(\forall Y, \left(\operatorname{rootsOf}\left(p, Y\right) \land \operatorname{different}\left(Y\right)\right) \Rightarrow \operatorname{length}\left(Y\right) \le \operatorname{length}\left(\operatorname{list}\left(p\right)\right))}\right) \land \operatorname{length}\left(\operatorname{list}\left(p\right)\right) \le \operatorname{degree}\left(\operatorname{sep}\left(p\right)\right)\right) \land \operatorname{length}\left(\operatorname{list}\left(p\right)\right) \le \operatorname{degree}\left(p\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.number_of_real_roots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

allRootsOnce(p, X) says that the list X consists of real roots of p and contains each of them once up to equality, and rootsOf(p, Y) with different(Y) that Y consists of real roots no two of which are equal. The theorem states the last two parts with the number of coefficients, which is the degree plus one.

These are Omega.RatioPolynomial.IsRootList.length_eq_realRoots, length_le_realRoots and length_realRoots_lt_size.

**Theorem 1.4 (Two real roots are equal or a computed distance apart).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(0 < \operatorname{gap}\left(p\right) \land {(\forall x, y, \left(\operatorname{isRoot}\left(p, x\right) \land \operatorname{isRoot}\left(p, y\right)\right) \Rightarrow \left(x = y \lor \left(x + \operatorname{gap}\left(p\right) \le y \lor y + \operatorname{gap}\left(p\right) \le x\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.roots_equal_or_separated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

gap(p) is a rational number computed from the coefficients. A comparison of two real numbers holds at every level, between the lower end on the left and the upper end on the right.

These are Omega.RatioPolynomial.Separation.gap_pos and IsRoot.overlap_or_rootGap.

**Theorem 1.5 (The computed multiplicities).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left({(\forall I, \operatorname{in}\left(I, \operatorname{list}\left(p\right)\right) \Rightarrow \operatorname{hasMultiplicity}\left(p, \operatorname{root}\left(p, I\right), \operatorname{mult}\left(p, I\right)\right))} \land {(\forall x, m, \operatorname{hasMultiplicity}\left(p, x, m + 1\right) \Leftrightarrow \left(\operatorname{divides}\left(\left(X - x\right)^{m + 1}, p\right) \land \left(\neg \operatorname{divides}\left(\left(X - x\right)^{m + 2}, p\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.multiplicities_computed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

mult(p, I) is a natural number computed from the coefficients. hasMultiplicity(p, x, m) says that the derivatives of p of all orders below m vanish at x, and that the one of order m has an interval value at x that avoids zero. Divisibility is that of polynomials with real coefficients, and X is their variable.

These are Omega.RatioPolynomial.hasMultiplicity_realRoot and hasMultiplicity_iff_divides.

**Theorem 1.6 (The factorization by multiplicity).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(\left(\left(p = \operatorname{lead}\left(p\right) \cdot \operatorname{powers}\left(p\right) \land {(\forall i, \operatorname{lead}\left(\operatorname{factor}\left(p, i\right)\right) = 1 \land {(\forall d, \operatorname{divides}\left(d \cdot d, \operatorname{factor}\left(p, i\right)\right) \Rightarrow \operatorname{divides}\left(d, 1\right))})}\right) \land {(\forall i, j, \left(\neg i = j\right) \Rightarrow {(\exists u, v, u \cdot \operatorname{factor}\left(p, i\right) + v \cdot \operatorname{factor}\left(p, j\right) = 1)})}\right) \land {(\forall x, i, \operatorname{isRoot}\left(\operatorname{factor}\left(p, i\right), x\right) \Leftrightarrow \operatorname{hasMultiplicity}\left(p, x, i + 1\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.factorization_by_multiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

factor(p, i) is the entry with the index i, counted from zero, of a list of polynomials with rational coefficients computed from p, and one beyond the end of the list. powers(p) is the product of the powers of factor(p, i) with the exponents i + 1, and lead(p) is the highest coefficient of p. So p is a constant times q1 times the square of q2 times the cube of q3 and so on. The polynomials d, u and v have rational coefficients.

These are Omega.RatioPolynomial.eqv_powerProduct, isSeparableDecomposition and isRoot_separableFactor_iff, with separable_iff_squares, IsSeparableDecomposition.lead_eq_one, IsSeparableDecomposition.separable_entry and IsSeparableDecomposition.comaximal of Omega.FieldPolynomial.

**Theorem 1.7 (The sum of the multiplicities).**

$${(\forall p, \left(\neg p = 0\right) \Rightarrow \left(\operatorname{total}\left(p\right) \le \operatorname{degree}\left(p\right) \land \left(\operatorname{total}\left(p\right) = \operatorname{degree}\left(p\right) \Leftrightarrow {(\exists a, K, p = a \cdot \operatorname{linearFactors}\left(K\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.total_multiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

total(p) is the sum of mult(p, I) over the list, a is a real number, and linearFactors(K) is the product of X - x over the members x of a finite list K of real numbers.

These are Omega.RatioPolynomial.total_multiplicity_le_degree and total_multiplicity_eq_degree_iff.

**Theorem 1.8 (The elementary symmetric functions of the roots).**

$${(\forall p, k, j, \left(\left(\left(\neg p = 0\right) \land \operatorname{total}\left(p\right) = \operatorname{degree}\left(p\right)\right) \land k + j = \operatorname{degree}\left(p\right)\right) \Rightarrow \operatorname{symmetric}\left(j, \operatorname{repeated}\left(p\right)\right) = \left(-1\right)^{j} \cdot \frac{\operatorname{coeff}\left(p, k\right)}{\operatorname{coeff}\left(p, \operatorname{degree}\left(p\right)\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealRoots.symmetric_functions_of_roots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

repeated(p) lists the computed real roots, each as often as its multiplicity, and symmetric(j, K) is the elementary symmetric function of degree j of the members of K. For j = 1 it is the sum and for j equal to the degree the product of the roots.

This is Omega.RatioPolynomial.elementarySymmetric_repeatedRoots.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.all_real_roots_isolated`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.factorization_by_multiplicity`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.multiplicities_computed`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.number_of_real_roots`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.roots_equal_or_separated`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.sign_changes_of_separable_part`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.symmetric_functions_of_roots`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealRoots.total_multiplicity`
