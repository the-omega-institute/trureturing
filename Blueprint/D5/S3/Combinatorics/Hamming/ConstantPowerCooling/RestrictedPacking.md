# Exact capacity

## Abstract

Packing edges with restricted endpoints.

**Theorem 1.1 (Extending an interior optimum).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking.exact_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking.exact_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Record only the restricted endpoints of each edge. Take every edge with empty support and one representative for each distinct singleton support. The remaining usable supports avoid these singleton vertices, so any optimal packing on the interior extends by all the chosen edges. Conversely each packing uses at most one edge per touched singleton vertex, and its nonempty supports avoiding those vertices form an interior packing. With all endpoints restricted in a simple graph the interior problem is ordinary matching.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking.exact_capacity`
