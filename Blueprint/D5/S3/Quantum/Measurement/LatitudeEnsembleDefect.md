# Sharp ensemble comparison on a finite set of populations

## Abstract

How different can a Ramsey readout be for two preparations of the same clock state?

**Definition 1.1 (Clock preparations and weighted coherences).**

Lean statement: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.density`

*Formalization.* `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.density` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each latitude has population p and a pure-state coherence of magnitude k = √(p(1−p)). Classical weights sum to one. The average phase at each latitude lies in the disk of its assigned weight. A disk entry splits into two antipodal pure phases with nonnegative weights. The off-diagonal entry of the output is obtained by multiplying the coherence at each latitude by its prescribed complex factor c.

**Definition 1.2 (One common Ramsey port).**

Lean statement: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.bright`

*Formalization.* `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.bright` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A balanced interference readout with phase zero measures one half plus the real part of the density matrix’s upper off-diagonal entry.

**Definition 1.3 (Comparison at equal input).**

Lean statement: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.gaps`

*Formalization.* `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.gaps` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two ensembles must have identical input matrices, including the diagonal populations. Apply the same response law and compare the absolute difference of the two bright-port probabilities.

**Theorem 1.4 (The sharp probability difference).**

Lean statement: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.sharp_ramsey`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.sharp_ramsey` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite nonempty grid, the largest observable difference is twice the infimum, over one complex constant z, of the maximum of k|c−z|. It vanishes exactly when c is constant on all latitudes with nonzero coherence. Pure energy eigenstates impose no restriction. The upper bound subtracts a common z at equal input, which cancels in the output difference. For the converse, Hahn–Banach supplies a norming functional on the quotient by the span of k. The proof constructs two preparations from its coefficients. Their phase sums have opposite signs and equal populations, their inputs agree, and the common phase-zero readout attains the bound. The conclusion treats this finite set of populations and a common detector. Extending a finite check to a continuous, unsampled response requires additional information about that response.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.bright`
- Truth anchor: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.density`
- Truth anchor: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.gaps`
- Truth anchor: `D5/S3/Quantum/Measurement/LatitudeEnsembleDefect.sharp_ramsey`
