# When repeated detector hits certify product recovery

## Abstract

Stabilization of powers characterizes exact recovery from repeated detector covers.

**Definition 1.1 (How often a probe changes).**

Lean statement: `D5/S1/Dynamics/Symbolic/DetectorCompression.hits`

*Formalization.* `D5/S1/Dynamics/Symbolic/DetectorCompression.hits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix a probe in a finite monoid. Count the positions in the list whose letter changes that probe under right multiplication. Each position is tested against the original probe. Equal letters in different positions count separately.

**Theorem 1.2 (Aperiodicity and exact compression).**

Lean statement: `D5/S1/Dynamics/Symbolic/DetectorCompression.result`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/DetectorCompression.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep a list of pairwise commuting factors. For each omitted letter, every probe that it changes must have at least the monoid size minus one hits among the kept positions. Dropping such a suffix always preserves the product exactly when all powers stabilize at a common exponent.

Use the retained product as probe. Each hit strictly decreases the principal right ideal of the running product. If a dropped letter still changed the final product, the last ideal would contain at least two elements. This leaves too few strict decreases for the required count. Conversely, keep one less than the monoid size in copies of a single letter and drop one more copy. The compression law forces two consecutive powers to coincide.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/DetectorCompression.hits`
- Truth anchor: `D5/S1/Dynamics/Symbolic/DetectorCompression.result`
