# Residual robustness at a bounded support endpoint

## Abstract

The essential support endpoint classifies minima that survive a positive error budget.

**Theorem 1.1 (The reciprocal-weighted endpoint atom gives the exact budget).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint.stable_iff_endpoint_atom`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint.stable_iff_endpoint_atom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite carrier measure on a ray bounded away from zero and a closed band whose upper ray has zero mass. The integrable density is nonnegative on the open band. The essential upper endpoint s bounds the carrier almost everywhere, and every open ray starting below s has positive carrier mass.

For a strictly positive reciprocal error budget, every threshold survives if s lies at or below the left band endpoint. Otherwise a threshold survives all signed integrable errors within the budget exactly when the threshold lies at or above s and the budget is at most the integral of g(w)/w over the singleton at s. Equality with that budget is allowed.

The absolute hinge difference is continuous and nondecreasing in w. Its essential supremum equals its value at s, which replaces each threshold by its minimum with s. Below s a larger threshold gives a strictly positive error allowance against a nonincreasing unperturbed residual. At and above s, the remaining comparisons are the minimum test at the right endpoint of a tilted stop-loss objective. The closed weighted tail at s consists of its atom. When s equals the right band endpoint, that atom has zero mass.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint.stable_iff_endpoint_atom`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness](CarrierResidualRobustness.md)
