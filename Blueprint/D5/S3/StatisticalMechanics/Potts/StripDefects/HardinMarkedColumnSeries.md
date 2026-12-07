# The marked crossed-column generating series

## Abstract

A single marked gap in a three-colour strip gives a determinant-squared denominator.

The strip has height h = r + 2 for a natural number r, k columns and free longitudinal boundaries. The layer notation of Salas and Sokal, Section 3.1, equations (3.1)–(3.11), specializes to E′ empty, so H = I. The between-column bonds join equal or adjacent row indices. At uniform coupling v = x − 1, the spin transfer entry is x to the power of the gap defect count. The constant and linear coefficient matrices are therefore the zero- and one-defect transfers.

**Definition 1.1 (Labelled columns).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.Column`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.Column` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Column(r) is the type of functions from the r + 2 row indices to the three colour labels.

**Definition 1.2 (Defects in one gap).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.collision`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.collision` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For two labelled columns p and t of height r + 2, collision(p,t) sums the equality indicators at equal row indices and the indicators for both orientations of every adjacent pair of row indices.

**Definition 1.3 (Fixed defect transfer).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.hit`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.hit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each r and j, hit(r,j) is the rational square matrix with entry 1 exactly when the gap between its two column indices has j defects. Every other entry is 0.

**Definition 1.4 (Canonical arrays of a given size).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.count`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.count` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each r and k, count(r,k) counts three-colour arrays with r + 2 rows and k columns having exactly one monochromatic bond and introducing colours in row-major order, as in Hardin’s OEIS A229534.

**Definition 1.5 (Canonical count series).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.counts`

*Formalization.* `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.counts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each r, coefficient n of counts(r) in the rational formal power series ring is count(r,n+1).

**Theorem 1.6 (Marked resolvent and reduced denominator).**

Lean statement: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.result`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each r, set F = counts(r), C₀ = hit(r,0), C₁ = hit(r,1), A = I − XC₀ over the rationals adjoined a polynomial variable, and S = (I − XC₀)⁻¹ over the rational formal power series ring. Then F = X·1ᵀSC₁S1/6. There exists a rational polynomial p such that det(A) has constant coefficient 1, det(A)²F equals p as a formal power series, and the reduced denominator of p/det(A)² divides det(A)². The labelled transfer starts in budget one and ends in budget zero. Its block from one to zero contains the sole marked gap, with zero-defect stretches on either side. The empty gap sequence contributes zero. For two or more columns a monochromatic array has at least four defects, so each one-defect array has six distinct global relabellings. The adjugate identity clears both resolvent factors.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.Column`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.collision`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.count`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.counts`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.hit`
- Truth anchor: `D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries.result`
- Dependency: [D5/S1/Recurrence/FiniteTransferSeries](../../../../S1/Recurrence/FiniteTransferSeries.md)
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/HardinA233177Canonical](../../../Combinatorics/TraceAvoidingArrays/HardinA233177Canonical.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/StripDefects/DefectTransfer](DefectTransfer.md)
