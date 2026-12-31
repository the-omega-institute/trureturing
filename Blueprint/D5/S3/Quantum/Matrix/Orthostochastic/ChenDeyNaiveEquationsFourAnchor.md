# Actual anchor identities and near-clean orthostochasticity

## Abstract

ChenDeyNaiveEquationsFourAnchor

This is a native component of the positive order-four Chen–Dey proof: it consumes the existing actual naive and orthostochastic predicates, formalizes normalized witness systems and the weighted signed anchor identity, and gives a true near-clean lift. It does not itself settle every positive matrix.

**Theorem 1.1 (Normalize an actual column witness).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedColumnWitness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedColumnWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

An actual ColumnNaive witness for columns zero and j admits global sign normalization to positive sign at row zero.

**Theorem 1.2 (Normalize an actual row witness).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedRowWitness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedRowWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

An actual RowNaive witness for rows zero and i admits global sign normalization to positive sign at column zero.

**Definition 1.3 (Actual normalized column anchor signs).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.ColumnAnchorSigns`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.ColumnAnchorSigns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Each nonzero column index has a true signed radical balance against column zero; column zero and reference row zero signs are positive.

**Definition 1.4 (Actual normalized row anchor signs).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.RowAnchorSigns`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.RowAnchorSigns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Each nonzero row index has a true signed radical balance against row zero, normalized at column zero.

**Theorem 1.5 (All naive equations supply anchor witnesses).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.existsAnchorSigns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.existsAnchorSigns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The actual owner SatisfiesNaive supplies independent normalized row and column anchor witness systems without global compatibility.

**Definition 1.6 (Column-gauged signed magnitude matrix).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorGauge`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorGauge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Entry i,j is the normalized column witness sign c(j,i) times the square root of B(i,j).

**Theorem 1.7 (Near-clean Gram completion).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanGram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

For a signed magnitude matrix with the original squares, strictly positive first column orthogonal to all other columns, and at most one possibly nonzero off-diagonal entry in the first row of its Gram matrix, the actual original matrix is orthostochastic.

**Theorem 1.8 (Near-clean actual anchor).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanAnchor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanAnchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Actual normalized witnesses agree in every anchored row pair except at most one. The positive first-column condition and signed Gram argument yield a real orthogonal lift.

**Theorem 1.9 (Clean actual anchor).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.cleanAnchor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.cleanAnchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Actual normalized witnesses agree in every anchored row pair. This is the zero-exception specialization of near-clean anchor completion.

**Definition 1.10 (Signed weighted anchor defect).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorDefect`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorDefect` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

At rectangle (0,k;0,j), the signed defect is twice the column-minus-row parity, times the product of the four actual square-root magnitudes.

**Theorem 1.11 (All nine true signed defects sum to zero).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorSignedDefectSum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorSignedDefectSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

For actual normalized row and column witnesses on any doubly stochastic order-four matrix, the exact sum of signed defects at anchor (0,0), over k,j distinct from zero, vanishes. No uniqueness or strict positivity is required.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.ColumnAnchorSigns`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.RowAnchorSigns`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorDefect`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorGauge`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.anchorSignedDefectSum`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.cleanAnchor`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.existsAnchorSigns`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanAnchor`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.nearCleanGram`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedColumnWitness`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.normalizedRowWitness`
- Dependency: [D5/S3/Quantum/Matrix/ChenDeyNaiveEquationsFive](../ChenDeyNaiveEquationsFive.md)
