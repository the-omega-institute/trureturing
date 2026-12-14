# Sharp Four-Dimensional Skew Compression

## Abstract

The two leading rotation speeds determine the determinant range on real four-planes.

**Theorem 1.1 (The exact attained range).**

$$\begin{aligned}\operatorname{range}\left(Q, \operatorname{det}\left(\operatorname{compression}\left(T, Q\right)\right)\right)\\= \operatorname{empty}\left(\right) \operatorname{if}\left(\operatorname{dim}\left(E\right)<4\right)\\= \operatorname{singleton}\left(a^{2}b^{2}\right) \operatorname{if}\left(\operatorname{dim}\left(E\right)=4\right)\\= \operatorname{Icc}\left(0, a^{2}b^{2}\right) \operatorname{if}\left(\operatorname{dim}\left(E\right)>4\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FourObservableCompression.sharp_compression_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The leading orthogonal planes have nonnegative speeds a and b with b at most a. The full operator has norm at most a, and its restriction to the orthogonal complement of the chosen first plane has norm at most b.

The compressed speeds are at most a and b respectively. For the second bound, use a unit vector in the four-plane orthogonal to both basis vectors of the first ambient plane.

Below dimension four there is no orthonormal four-frame. In dimension four every frame spans the ambient space, giving the single value a squared times b squared. In larger dimension, rotate one vector of the second plane toward an orthogonal unit vector. Multiplying that vector's original component by t multiplies the determinant by t squared. The endpoint and every intermediate value are attained, including when the interval is the singleton zero.

**Theorem 1.2 (Equality at a positive maximum).**

$$\begin{aligned}\operatorname{det}\left(\operatorname{compression}\left(T, Q\right)\right)=a^{2}b^{2}\\\Leftrightarrow \exists U, \operatorname{transpose}\left(U\right)U=1 \land\\\forall x, \operatorname{T}\left(\operatorname{Q}\left(\operatorname{U}\left(x\right)\right)\right)=\operatorname{Q}\left(\operatorname{U}\left(\operatorname{skewCanonical}\left(a, b, x\right)\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FourObservableCompression.compression_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a positive maximum the compressed speeds equal the two leading speeds. On each of the four block vectors the projected and ambient norms agree, so its image under the skew operator stays in the four-plane. Conversely, an orthogonal frame carrying the two ambient blocks gives the maximal determinant.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FourObservableCompression.compression_maximum_iff`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FourObservableCompression.sharp_compression_range`
