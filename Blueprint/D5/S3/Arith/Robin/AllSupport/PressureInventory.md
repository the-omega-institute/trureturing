# Robin pressure and the excess prime inventory

## Abstract

The actual integer inventory supplies the correction to the Chebyshev tail.

**Theorem 1.1 (Exact pressure correction).**

Lean statement: `D5/S3/Arith/Robin/AllSupport/PressureInventory.pressure_eq_theta_and_inventory_tails`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/AllSupport/PressureInventory.pressure_eq_theta_and_inventory_tails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real pricing height at least two, the excess of the strict optimizer's logarithmic inventory over the Chebyshev function is absolutely integrable against the activation density on the upper tail. The centered pressure plus the signed Chebyshev tail equals the negative of this inventory integral. The finite-interval identity uses the pressure integral through every activation event, and the square-root bound on the inventory supplies convergence at infinity.

## References

- Truth anchor: `D5/S3/Arith/Robin/AllSupport/PressureInventory.pressure_eq_theta_and_inventory_tails`
- Dependency: [D5/S3/Arith/Robin/AllSupport/PressureTail](PressureTail.md)
- Dependency: [D5/S3/Arith/Robin/EulerLayerRootCorrection](../EulerLayerRootCorrection.md)
