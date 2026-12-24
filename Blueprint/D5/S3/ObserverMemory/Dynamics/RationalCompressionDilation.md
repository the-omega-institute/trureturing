# Projection Completion and Auxiliary Dimension

## Abstract

Gram-factor projection completion, exact real rank, and a sharp rational family.

I and J are finite index types, with decidable equality on I. K is a linearly ordered field. Real matrix inequalities use positive semidefinite order. Mat gives the row index, column index and field. For a matrix R on the sum of two index types, upperLeft extracts its first diagonal block.

**Theorem 1.1 (The Gram-factor criterion).**

$$\forall (A : \operatorname{Mat}\left(I, I, K\right)), A^{T} = A \Rightarrow ((\exists (R : \operatorname{Mat}\left(\operatorname{Sum}\left(I, J\right), \operatorname{Sum}\left(I, J\right), K\right)), (R^{T} = R \land \left(R \cdot R = R \land \operatorname{upperLeft}\left(R\right) = A\right))) \Leftrightarrow (\exists (B : \operatorname{Mat}\left(I, J, K\right)), B \cdot B^{T} = A \cdot (1 - A)))$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.compression_gram_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first diagonal block of the projection equation gives the necessary Gram identity. For the converse invert A on its range, giving C, and use B transpose C B in the last diagonal block. The null Gram of (1 minus A C) B forces that matrix to vanish.

**Theorem 1.2 (Exact real auxiliary dimension).**

$$\forall (A : \operatorname{Mat}\left(I, I, \mathbb{R}\right)), \forall (n : \mathbb{N}), (0 \le A \land A \le 1) \Rightarrow ((\exists (R : \operatorname{Mat}\left(\operatorname{Sum}\left(I, \operatorname{Fin}\left(n\right)\right), \operatorname{Sum}\left(I, \operatorname{Fin}\left(n\right)\right), \mathbb{R}\right)), (R^{T} = R \land \left(R \cdot R = R \land \operatorname{upperLeft}\left(R\right) = A\right))) \Leftrightarrow \operatorname{rank}\left(A \cdot (1 - A)\right) \le n)$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.real_projection_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive contraction, the defect is positive semidefinite. Its nonzero eigenvalues give a real Gram factor with exactly the rank of the defect as its column count. The rank of any Gram factor is at most its number of columns.

**Definition 1.3 (The sharp diagonal compression).**

$$\forall (m : \mathbb{N}), \operatorname{sharpCompression}\left(m\right) = \operatorname{diagonal}\left(\Lambda i \in \operatorname{Fin}\left(m + 1\right) \mapsto \operatorname{if}\left(i = \operatorname{last}\left(m\right), \frac{1}{8}, \frac{1}{2}\right)\right)$$

*Formalization.* `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.sharpCompression` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use m diagonal entries equal to one half and a final entry equal to one eighth.

**Theorem 1.4 (Exact rational auxiliary dimension).**

$$\forall (m : \mathbb{N}), \forall (n : \mathbb{N}), (\exists (R : \operatorname{Mat}\left(\operatorname{Sum}\left(\operatorname{Fin}\left(m + 1\right), \operatorname{Fin}\left(n\right)\right), \operatorname{Sum}\left(\operatorname{Fin}\left(m + 1\right), \operatorname{Fin}\left(n\right)\right), \mathbb{Q}\right)), (R^{T} = R \land \left(R \cdot R = R \land \operatorname{upperLeft}\left(R\right) = \operatorname{sharpCompression}\left(m\right)\right))) \Leftrightarrow m + 4 \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.sharp_projection_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Align the first unit row by a rational reflection and remove its coordinate. The final row has squared norm seven after scaling and requires four coordinates by Gauss–Legendre. The four coordinates (2,1,1,1) attain this bound.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.compression_gram_iff`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.real_projection_dimension`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.sharpCompression`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.sharp_projection_dimension`
- Dependency: [D5/S3/QuadraticForms/LegendreThreeSquares](../../QuadraticForms/LegendreThreeSquares.md)
