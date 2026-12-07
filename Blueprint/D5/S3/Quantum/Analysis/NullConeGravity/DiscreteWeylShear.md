# A discrete shear obstructs a regular Weyl state

## Abstract

A normalized Weyl coefficient cannot be invariant under a nonzero discrete shear and continuous in the first parameter at zero for every fixed second parameter.

**Theorem 1.1 (A single nonzero shear step forces nonregularity).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/DiscreteWeylShear.no_stationary_regular_weyl_shear`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/DiscreteWeylShear.no_stationary_regular_weyl_shear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a complex inner-product space take a unit vector and a two-parameter family of linear isometric equivalences. The family is the identity at the origin and its two axes satisfy the Weyl commutator with phase given by the product of their real parameters. At every fixed second parameter assume the vector coefficient is continuous in the first parameter at zero.

Invariance under adding a fixed nonzero multiple of the first parameter to the second leads to a contradiction. For a fixed second parameter b, start the first parameter at b divided by n times the shear step. Iterating n times and passing to the limit makes each vertical coefficient equal to the coefficient at the origin.

Each vertical unitary then fixes the state vector. For a nonzero horizontal parameter, choose a vertical parameter that makes the Weyl phase minus one. Preservation of inner products forces the horizontal coefficient to vanish. Continuity at the origin contradicts its unit value there.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/DiscreteWeylShear.no_stationary_regular_weyl_shear`
