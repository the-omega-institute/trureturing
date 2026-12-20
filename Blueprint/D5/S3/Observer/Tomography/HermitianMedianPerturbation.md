# Hermitian median perturbation with a low-rank shift

## Abstract

Hermitian median perturbation with a low-rank shift

**Theorem 1.1 (Entrywise noise bounds the middle eigenvalue).**

Lean statement: `D5/S3/Observer/Tomography/HermitianMedianPerturbation.median_noise_of_rank_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/HermitianMedianPerturbation.median_noise_of_rank_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and E be Hermitian matrices of size 2q+1. Suppose A minus a scalar c times the identity has rank at most q. The noise E has diagonal zero and all off-diagonal entries have norm at most ε. The middle eigenvalue of A+E lies between c−2qε and c+2qε.

Gershgorin's theorem bounds the noise eigenvalues in absolute value by the largest row sum. Apply the thresholded Weyl inequality to the shifted matrix and its negative. At most q eigenvalues can cross either boundary. The middle eigenvalue has at least q+1 eigenvalues on each of its two closed sides.

## References

- Truth anchor: `D5/S3/Observer/Tomography/HermitianMedianPerturbation.median_noise_of_rank_shift`
