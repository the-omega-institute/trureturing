# Rational interval streams and real arithmetic

## Abstract

Operations on rational interval streams compute the operations on their reals.

Streams here have rational endpoints. For a real number r, liesIn(r, I) says that r belongs to every interval of I. The operations and the width are those of the module on the arithmetic of interval streams, and the inverse and avoidsZero, which asks that both endpoints have the same sign at every level, are those of the module on inverses; ordered, keeps, nested and overlap are those of the module on levelwise overlap. A stream is regular when it is ordered, keeps its bounds and for every rational e > 0 has a level of width below e.

**Theorem 1.1 (The reals in a product are the products of the reals).**

$${(\forall I, J, \left(\left(\left(\operatorname{keeps}\left(I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{keeps}\left(J\right)\right) \land \operatorname{ordered}\left(J\right)\right) \Rightarrow {(\forall z, \left(\operatorname{liesIn}\left(z, I \cdot J\right) \Leftrightarrow {(\exists x, y, \left(\operatorname{liesIn}\left(x, I\right) \land \operatorname{liesIn}\left(y, J\right)\right) \land x \cdot y = z)}\right) \land \left(\operatorname{liesIn}\left(z, I + J\right) \Leftrightarrow {(\exists x, y, \left(\operatorname{liesIn}\left(x, I\right) \land \operatorname{liesIn}\left(y, J\right)\right) \land x + y = z)}\right))})} \land {(\forall I, z, \left(\operatorname{liesIn}\left(z, \operatorname{neg}\left(I\right)\right) \Leftrightarrow \operatorname{liesIn}\left(-z, I\right)\right) \land \left(\operatorname{avoidsZero}\left(I\right) \Rightarrow \left(\operatorname{liesIn}\left(z, \operatorname{inverse}\left(I\right)\right) \Leftrightarrow \operatorname{liesIn}\left(\frac{1}{z}, I\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealArithmetic.lies_in_operations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The widths need not shrink: a stream may close in on a real interval, and the operations then act on these intervals as sets. In the last clause 1/z is 0 for z = 0, which does not lie in I. The clauses on negatives and inverses need neither the order of endpoints nor kept bounds.

If I is ordered and keeps its bounds, its lower endpoints converge to their supremum L, its upper endpoints to their infimum U, and the reals in all intervals form [L, U]. If z lies in all intervals of IJ, it lies between the limits of their endpoints, which are the least and the greatest corner product of [L, U] and the corresponding interval for J. By the theorem on the range of a product, applied over the reals, z is a product of a point of each. For sums the two points are chosen directly.

For products and sums neither hypothesis can be omitted. The product of any stream I with const(0) is constantly [0, 0] and contains 0, so the first equivalence fails whenever I has no real number in common to all its intervals. An example that is ordered but does not keep its bounds alternates between [0, 1] and [2, 3]; an example that keeps its bounds but is not ordered has constant lower endpoint 1 and upper endpoint 0. For sums, add to the first example the stream alternating between [4, 5] and [2, 3], which gives constantly [4, 6], and to the second the constant stream [0, 1], which gives constantly [1, 1]. For the inverse, the constant stream [−1, 1] contains 1/2, but its inverse contains no real number. These examples are not formalized here.

**Theorem 1.2 (Regular streams up to overlap are the real numbers).**

$$\left(\left({(\forall x, {(\exists I, \left(\left(\operatorname{nested}\left(I\right) \land {(\forall n, \operatorname{width}\left(I, n\right) = \frac{1}{2^{n}})}\right) \land \operatorname{regular}\left(I\right)\right) \land \operatorname{liesIn}\left(x, I\right))})} \land {(\forall I, \operatorname{regular}\left(I\right) \Rightarrow {(\exists! x, \operatorname{liesIn}\left(x, I\right))})}\right) \land {(\forall I, x, \left(\operatorname{regular}\left(I\right) \land \operatorname{liesIn}\left(x, I\right)\right) \Rightarrow \left(\left(\left(\operatorname{regular}\left(\operatorname{neg}\left(I\right)\right) \land \operatorname{liesIn}\left(-x, \operatorname{neg}\left(I\right)\right)\right) \land \left(x \ne 0 \Leftrightarrow {(\exists N, {(\forall n, N \le n \Rightarrow \left({(0 < \operatorname{lower}\left(I, n\right) \land 0 < \operatorname{upper}\left(I, n\right))} \lor {(\operatorname{lower}\left(I, n\right) < 0 \land \operatorname{upper}\left(I, n\right) < 0)}\right))})}\right)\right) \land \left(\operatorname{avoidsZero}\left(I\right) \Rightarrow \left(\operatorname{regular}\left(\operatorname{inverse}\left(I\right)\right) \land \operatorname{liesIn}\left(\frac{1}{x}, \operatorname{inverse}\left(I\right)\right)\right)\right)\right))}\right) \land {(\forall I, J, x, y, \left(\left(\operatorname{regular}\left(I\right) \land \operatorname{regular}\left(J\right)\right) \land \left(\operatorname{liesIn}\left(x, I\right) \land \operatorname{liesIn}\left(y, J\right)\right)\right) \Rightarrow \left(\left(\left(\left(\left(\operatorname{overlap}\left(I, J\right) \Leftrightarrow x = y\right) \land \operatorname{regular}\left(I + J\right)\right) \land \operatorname{liesIn}\left(x + y, I + J\right)\right) \land \operatorname{regular}\left(I \cdot J\right)\right) \land \operatorname{liesIn}\left(x \cdot y, I \cdot J\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/RealArithmetic.regular_streams_are_reals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each regular stream has one real number, every real number occurs, already for nested streams of width 1/2 to the power n at level n, and overlap is equality of these numbers. Sums, negatives, products and, for nonzero numbers after dropping finitely many levels, inverses of streams carry the corresponding real numbers. So overlap can be used as equality in computations with streams, without forming a quotient type: every polynomial identity that holds for real numbers holds for regular streams up to overlap. This packaged form is not a separate Lean declaration. Regularity prescribes no rate; the rates of sums, products and inverses are given by the explicit moduli in the two preceding modules.

For a real x the stream with lower endpoint ⌊2ⁿx⌋/2ⁿ and upper endpoint (⌊2ⁿx⌋ + 1)/2ⁿ is nested. Overlap of two regular streams gives a common real, which must be the one real of each. Regularity of a product follows from the previous theorem: its only common real is xy, and a stream that keeps its bounds and has exactly one common real has arbitrarily small widths. If x is nonzero, some interval is narrower than |x| and therefore lies on one side of zero; the kept bounds extend this to all later levels.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealArithmetic.lies_in_operations`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/RealArithmetic.regular_streams_are_reals`
- Dependency: [D5/S3/Analysis/IntervalStreams/CommonReal](CommonReal.md)
- Dependency: [D5/S3/Analysis/IntervalStreams/Inverse](Inverse.md)
