# Lifting Prime-Order Matrices

## Abstract

For distinct primes p and q and a positive ring exponent k, matrices of order q lift through reduction from ZMod(p^k) to ZMod(p).

**Theorem 1.1 (Order of the reduction kernel).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.card_reduceGL_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.card_reduceGL_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting the identity identifies the kernel of matrix reduction with matrices over the additive scalar reduction kernel. Its order is a power of p.

**Theorem 1.2 (Lifting while preserving prime order).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.lift_prime_order`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.lift_prime_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lift entries and use localness of reduction to reflect invertibility. The qth power lies in the reduction kernel. Raising the lift to the order of that kernel gives an element of order q, whose residue is an automorphism power with exponent coprime to q.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.card_reduceGL_kernel`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.lift_prime_order`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/Construction](Construction.md)
