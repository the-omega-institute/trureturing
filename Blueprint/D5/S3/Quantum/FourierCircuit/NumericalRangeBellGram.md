# Exact planar signed axes and paired Bell Gram cap

## Abstract

Exact planar signed axes and paired Bell Gram cap

**Theorem 1.1 (Actual ambient coefficients split into orthogonal signed modes).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.ambient_two_mode`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.ambient_two_mode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Independently rotate the two supplied orthonormal support planes. The same ambient coefficient tensor then becomes a sum of two signed outer products, and each resulting pair remains orthonormal. Neither a shared eigenframe nor positive singular values are assumed.

**Theorem 1.2 (The literal planar Bell cap is a two-inequality Gram test).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.actual_planar_gram_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.actual_planar_gram_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two cyclic moments of the actual paired Grams determine a square-root-free polynomial cap. No Gram commutativity is assumed. A physical Pauli positivity application additionally requires presenting the actual support planes and invoking the corresponding Bell witness.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.actual_planar_gram_cap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.ambient_two_mode`
