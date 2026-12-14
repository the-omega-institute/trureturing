# Sharp Four-Dimensional Skew Compression

## Abstract

The two leading rotation speeds determine the determinant range on real four-planes.

Let E be a finite-dimensional real inner product space and F the ordered index set with two left and two right indices. Frame(E) consists of the linear isometries from the real Euclidean space on F to E. Here T is real-linear and Mat(F,R) consists of real square matrices on F. A matrix acts on column vectors on F. The operator K(a,b) has block matrix with zero diagonal blocks, upper right block minus diag(a,b) and lower left block diag(a,b).

A LeadingPlanes(T,a,b) certificate gives T adjoint equal to minus T, 0 ≤ b ≤ a, and a frame L with T(Lx)=L(K(a,b)x) for every x. It bounds the norm of Tx by a times the norm of x for every x in E, and by b times the norm of x when x is orthogonal to the first left and first right vectors of L.

**Theorem 1.1 (The exact attained range).**

$$\begin{aligned}\forall T:E\to E, \forall a,b\in \mathbb{R},\\(4\le \operatorname{dim}\left(E\right)\implies \operatorname{LeadingPlanes}\left(T, a, b\right))\implies\\\{\operatorname{det}\left(Q^{*}TQ\right)\mid Q\in \operatorname{Frame}\left(E\right)\}=\begin{cases}\emptyset&\operatorname{dim}\left(E\right)<4\\\{a^{2}b^{2}\}&\operatorname{dim}\left(E\right)=4\\{}[0,a^{2}b^{2}]&\operatorname{dim}\left(E\right)>4\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FourObservableCompression.sharp_compression_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compressed speeds are at most a and b respectively. For the second bound, use a unit vector in the four-plane orthogonal to both basis vectors of the first ambient plane.

Below dimension four there is no orthonormal four-frame. In dimension four every frame spans the ambient space, giving the single value a squared times b squared. In larger dimension, rotate one vector of the second plane toward an orthogonal unit vector. Multiplying that vector's original component by t multiplies the determinant by t squared. The endpoint and every intermediate value are attained, including when the interval is the singleton zero.

**Theorem 1.2 (Equality at a positive maximum).**

$$\begin{aligned}\forall T:E\to E, \forall a,b\in \mathbb{R},\\\forall L:\operatorname{LeadingPlanes}\left(T, a, b\right), 0<b\implies \forall Q\in \operatorname{Frame}\left(E\right),\\(\operatorname{det}\left(Q^{*}TQ\right)=a^{2}b^{2}\\\Leftrightarrow \exists U\in \operatorname{Mat}\left(F, \mathbb{R}\right), U^{t}U=1\land\\(\forall x\in \mathbb{R}^{F}, \operatorname{T}\left(\operatorname{Q}\left(Ux\right)\right)=\operatorname{Q}\left(U\operatorname{K}\left(a, b\right)x\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FourObservableCompression.compression_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a positive maximum the compressed speeds equal the two leading speeds. On each of the four block vectors the projected and ambient norms agree, so its image under the skew operator stays in the four-plane. Conversely, an orthogonal frame carrying the two ambient blocks gives the maximal determinant.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FourObservableCompression.compression_maximum_iff`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FourObservableCompression.sharp_compression_range`
