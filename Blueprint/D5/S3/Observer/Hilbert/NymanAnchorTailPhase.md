# Phase correction for the omitted Nyman anchor cross-moment

## Abstract

Two centered periodic prefix sums control the omitted Nyman anchor cross-moment.

For a positive index k and cutoff M, the anchor cross-moment integrates the centered fractional-part function against the fractional part of 1/x over 0 < x <= 1/M. On the reciprocal cell indexed by j it equals the residue (j mod k)/k times w(j). The weight w(j) is the integral of t/(j+t)^2 on the unit interval.

**Theorem 1.1 (Phase-dependent bound for the actual omitted anchor integral).**

$$\lvert Q-A\rvert\le E W$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanAnchorTailPhase.actual_anchor_tail_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Q is the actual integral. A is the residue mean times H(M)-log(M)-gamma plus D times w(M), where H(M) is the harmonic number and gamma is Euler's constant. D averages the first centered prefix over one period beginning at M.

E is the largest absolute prefix after centering once more, and W is w(M)-w(M+1). The actual cell integral gives the extra factor t. The identity w(j)=log((j+1)/j)-1/(j+1) gives the exact sum of weights. The difference of two consecutive kernels is the sum of two nonnegative functions that decrease with j, so the two Abel summations bound the remainder by E times W.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanAnchorTailPhase.actual_anchor_tail_bound`
- Dependency: [D5/S3/Observer/Hilbert/NymanGramTailPhase](NymanGramTailPhase.md)
