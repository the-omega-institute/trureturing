# Stratified Tight Frames Basic

## Abstract

Matrix and vector interfaces for stratified unit norm tight frames.

**Definition 1.1 (Frames).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.Frames`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.Frames` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A synthesis matrix has D coordinate rows and N vector columns.

**Definition 1.2 (IsUNTF).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsUNTF`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsUNTF` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Unit Gram diagonal and frame operator (N/D) I.

**Definition 1.3 (target).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.target`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Welch average (N − D)/(D(N − 1)).

**Definition 1.4 (sqGram).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The squared absolute Gram entry for two labels.

**Definition 1.5 (column).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.column`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.column` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A synthesis column interpreted in the Euclidean coordinate space.

**Theorem 1.6 (sqGram_eq_inner).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram_eq_inner`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram_eq_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared Gram entry equals the squared absolute vector inner product.

**Theorem 1.7 (untf_columns).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.untf_columns`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.untf_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The synthesis equations give unit vector norms and tightness with constant N/D.

**Definition 1.8 (UNTF).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.UNTF`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.UNTF` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subtype of synthesis matrices satisfying the unit norm tight frame equations.

**Definition 1.9 (IsSUNTF).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsSUNTF`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsSUNTF` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A positive number R of unit norm tight matrix layers whose mean squared absolute Gram entry for every distinct pair of labels is the Welch value.

**Definition 1.10 (IsVectorUNTF).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsVectorUNTF`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsVectorUNTF` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finitely indexed family of unit vectors in a real inner product space. There exists a positive real constant c such that the sum of squared inner products against every test vector x equals c times the squared norm of x.

**Definition 1.11 (synthesis).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.synthesis`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.synthesis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix of coordinates of an ordered real vector family.

**Theorem 1.12 (isUNTF_synthesis).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isUNTF_synthesis`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isUNTF_synthesis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real vector tightness condition recovers the frame operator and its constant by polarization and trace.

**Theorem 1.13 (isVectorUNTF_columns).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isVectorUNTF_columns`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isVectorUNTF_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive D and N, the columns of a real matrix UNTF form a vector UNTF.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.Frames`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsSUNTF`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsUNTF`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.IsVectorUNTF`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.UNTF`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.column`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isUNTF_synthesis`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.isVectorUNTF_columns`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.sqGram_eq_inner`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.synthesis`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.target`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic.untf_columns`
