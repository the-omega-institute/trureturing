# Sharp size and coordinate diameter of rounded integer sum fibers

## Abstract

The half-away rounded integer sum map has sharp fiber-size and coordinate-diameter bounds in even dimension, and a sharp single-coordinate bound in every positive dimension.

**Theorem 1.1 (Sharp fiber size with half-away-from-zero rounding).**

Lean statement: `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer tuple of even length m at least two, add its total sum to each entry, divide each result by twice m, and round to the nearest integer. At an exact half the rounding is away from zero.

An accumulated tuple comes from a unique integer input precisely when its sum is divisible by m + 1. Each nonzero output label restricts its accumulated entry to a consecutive interval of 2m integers. The lower endpoint is included for positive labels and the upper endpoint for negative labels. A zero label permits 2m − 1 integers and can be enclosed in a length-2m interval. Shifting each interval by its starting point reduces an upper bound on the fiber to counting residue words with a fixed sum.

Modulo m + 1, the interval of letter indices comprises two full residue cycles with the final two letters removed. The deviation from uniformity in the m-fold sum count is governed by the counts of binary words on those two missing residues. Since m is even, the largest deviation occurs at the middle binomial coefficient.

Every fiber is finite. Its maximum size is ((2m)^m − 2^m)/(m + 1) plus the binomial coefficient of m choose m/2. Writing m = 2d, the constant label d(d + 1) is positive, uses full intervals, and puts their residue constraint at a maximizing sum. It therefore attains the bound.

**Theorem 1.2 (Sharp diameter at a prescribed coordinate).**

Lean statement: `D5/S3/ArithSums/RoundedSumFiber.sharp_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/RoundedSumFiber.sharp_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In even dimension m at least two, fix any input coordinate. Among pairs of inputs with the same rounded output, the largest absolute difference at that coordinate is the floor of (2m − 1) squared divided by m + 1. The bound can be attained with all output labels positive.

Each accumulated coordinate difference has magnitude at most 2m − 1. The prescribed input difference is the corresponding accumulated difference minus the total accumulated difference divided by m + 1. The bound comes from taking opposite extremes at the chosen coordinate and elsewhere. A correction at one other coordinate makes the total difference divisible by m + 1 and loses exactly the remainder in the upper bound. Shifting a positive output label places both accumulated tuples on the allowed residue class.

**Theorem 1.3 (Sharp diameter with every other coordinate fixed).**

Lean statement: `D5/S3/ArithSums/RoundedSumFiber.sharp_single_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/RoundedSumFiber.sharp_single_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In every positive dimension m, two inputs with a common rounded output that agree away from a prescribed coordinate can differ there by at most m − 1. The accumulated difference at that coordinate is twice the input difference. Starting from the all-ones input and increasing just that coordinate by m − 1 realizes equality, with the constant output one.

## References

- Truth anchor: `D5/S3/ArithSums/RoundedSumFiber.sharp_coordinate`
- Truth anchor: `D5/S3/ArithSums/RoundedSumFiber.sharp_fiber`
- Truth anchor: `D5/S3/ArithSums/RoundedSumFiber.sharp_single_coordinate`
