# Maximum fibers of the rounded integer sum map

## Abstract

In every positive even dimension the rounded integer sum map has an exact maximal fiber size, attained by an explicit positive constant label.

**Theorem 1.1 (Sharp fiber size with half-away-from-zero rounding).**

Lean statement: `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer tuple of even length m at least two, add its total sum to each entry, divide each result by twice m, and round to the nearest integer. At an exact half the rounding is away from zero.

An accumulated tuple comes from a unique integer input precisely when its sum is divisible by m + 1. Each nonzero output label restricts its accumulated entry to a consecutive interval of 2m integers. The lower endpoint is included for positive labels and the upper endpoint for negative labels. A zero label permits 2m − 1 integers and can be enclosed in a length-2m interval. Shifting each interval by its starting point reduces an upper bound on the fiber to counting residue words with a fixed sum.

Modulo m + 1, the interval of letter indices comprises two full residue cycles with the final two letters removed. The deviation from uniformity in the m-fold sum count is governed by the counts of binary words on those two missing residues. Since m is even, the largest deviation occurs at the middle binomial coefficient.

Every fiber is finite. Its maximum size is ((2m)^m − 2^m)/(m + 1) plus the binomial coefficient of m choose m/2. Writing m = 2d, the constant label d(d + 1) is positive, uses full intervals, and puts their residue constraint at a maximizing sum. It therefore attains the bound.

## References

- Truth anchor: `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber`
