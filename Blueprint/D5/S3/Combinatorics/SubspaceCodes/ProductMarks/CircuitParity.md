# Exact nonuniform mark bound for the weighted Walsh circuit

## Abstract

Exact nonuniform mark bound for the weighted Walsh circuit

**Theorem 1.1 (Nonuniform product-prior cap).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_product_weighted_circuit_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_product_weighted_circuit_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conditioned ranks are related by actual upward transport. The literal unequal physical shifts put the contributing same-parity records in an antichain. Under arbitrary independent odds this replaces the uniform rank count with the largest eligible rank coefficient.

**Theorem 1.2 (An exact centered experiment attains the chosen rank coefficient).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_rank_coefficient_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_rank_coefficient_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal physical weights center an eligible rank at zero without changing the independent odds. Other ranks have zero response, so choosing the maximum coefficient saturates the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_product_weighted_circuit_cap`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ProductMarks/CircuitParity.actual_rank_coefficient_attained`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/ProductMarks/LayerTransport](LayerTransport.md)
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](../WeightedCircuitParity.md)
