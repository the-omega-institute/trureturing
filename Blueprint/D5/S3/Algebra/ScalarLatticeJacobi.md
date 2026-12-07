# Finite scalar lattice Jacobi rigidity

## Abstract

The formal Jacobi identity forces an alternating finite scalar stencil on one axis to vanish.

**Theorem 1.1 (A zero Jacobi Laurent polynomial characterizes the zero stencil).**

Lean statement: `D5/S3/Algebra/ScalarLatticeJacobi.jacobiLaurent_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/ScalarLatticeJacobi.jacobiLaurent_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a characteristic-zero integral domain, take an alternating finitely supported scalar stencil indexed by two integer shifts. The sum of the three cyclic Laurent products is zero if and only if the stencil is zero.

For a nonzero stencil, choose a signed extremum of its support and an extremal entry in the corresponding column. At one Laurent exponent, the two rival contributions vanish outside these extrema. The remaining coefficient is the square of the selected nonzero entry.

The formal identity concerns one integer axis. The finite-period character test and extensions to more axes are developed in the associated experiment.

## References

- Truth anchor: `D5/S3/Algebra/ScalarLatticeJacobi.jacobiLaurent_eq_zero_iff`
