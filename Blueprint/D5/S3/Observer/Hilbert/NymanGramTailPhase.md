# Phase correction for the omitted Nyman Gram entries

## Abstract

Two centered periodic prefix sums bound the error in the omitted Nyman Gram integral.

For natural indices k, l and cutoff M, all positive, the omitted Gram entry integrates the product of the two centered fractional-part functions over 0 < x <= 1/M. On the reciprocal cell indexed by j, starting at j = M, the functions are (j mod k)/k and (j mod l)/l. The cell mass is 1/(j(j+1)).

**Theorem 1.1 (Cubic remainder for the actual omitted Gram integral).**

$$\lvert G-A\rvert\le\frac{2E}{M(M+1)(M+2)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanGramTailPhase.actual_gram_tail_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

G is the actual omitted Gram entry. Write p for the least common multiple of k and l and take the mean of their residue product over p cells. A is this mean divided by M, plus D divided by M(M+1). Here D averages the first centered prefix at lengths 1 through p for the sequence starting at M.

E is the maximum absolute second centered prefix at lengths 0 through p. Both centered prefixes repeat with period p. The first Abel summation replaces the centered residue product by its prefix against the first differences of the reciprocal cell masses. The second weights the cumulative sums of the centered first prefix by the second differences. The first differences are positive, decreasing, and have initial value 2/(M(M+1)(M+2)). Both boundary terms vanish.

This bound concerns a Gram product of two centered fractional-part terms. The anchor moment with an extra cell-coordinate weight requires a different estimate.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanGramTailPhase.actual_gram_tail_bound`
