# Endpoint and tilt factorization of the leading Cauchy hooks

## Abstract

Real endpoint evaluation and tilt for the leading signed Cauchy hooks.

**Theorem 1.1 (Factorization of the normal-equation response).**

$$\forall (L:\mathbb{R}) (U:\mathbb{R}) (k:\mathbb{N}) (m:\mathbb{N}) (n:\mathbb{N}) (A:\operatorname{Matrix}\left(m, n, \mathbb{R}\right)) , L<U \land n\le k \land \operatorname{NormalEquations}\left(L, U, k, A\right) \implies A=\operatorname{outputMoments}\left(L, U, k, m\right) \cdot \operatorname{inputMoments}\left(L, U, k, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.endpoint_tilt_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

NormalEquations supplies the real Gram and first tilt moments of the monic shifted Legendre modes and the normal-equation response at zero tilt. Evaluating the modes at the endpoints gives two outer products. The tilt moment contributes only in the top row and column. The finite solve divides each column by its positive monic squared norm.

**Theorem 1.2 (Exact initial third minor).**

$$\begin{gathered}\forall (L:\mathbb{R}) (U:\mathbb{R}) (k:\mathbb{N}) (A:\operatorname{Matrix}\left(3, 3, \mathbb{R}\right)) , \\{}0<L \land L<U \land 3\le k \land \operatorname{NormalEquations}\left(L, U, k, A\right) \implies \forall (a:\mathbb{R}) (b:\mathbb{R}) (c:\mathbb{R}) (d:\mathbb{R}) (e:\mathbb{R}) (f:\mathbb{R}) , \\{}\operatorname{let} G=\operatorname{signedHooks}\left(k, \operatorname{residualChange}\left(a, b, c\right), A, \operatorname{coefficientChange}\left(d, e, f\right)\right), \operatorname{det}\left(G\right)=-\operatorname{thirdMinorMagnitude}\left(L, U, k\right) \land \operatorname{det}\left(G\right)<0\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.signed_third_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit lower triangular residual change and the unit upper triangular coefficient change have determinant one. The products of the row and column signs cancel. The two endpoint factors and the tilt factor give the negative of thirdMinorMagnitude, with the full leading-coefficient ratios from the orthonormal output modes.

This is the finite formula in equation (16) under the source normal-equation and hook-coordinate premises. The Gram and tilt integral identities in those equations are supplied as premises. [Reviewed proof](https://github.com/the-omega-institute/trureturing-books/issues/10425#issuecomment-7693098620) and [formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/2078).

**Theorem 1.3 (Rank of a finite signed hook block).**

$$\begin{gathered}\forall (L:\mathbb{R}) (U:\mathbb{R}) (k:\mathbb{N}) (m:\mathbb{N}) (n:\mathbb{N}) (A:\operatorname{Matrix}\left(m, n, \mathbb{R}\right)) (R:\operatorname{Matrix}\left(m, m, \mathbb{R}\right)) (C:\operatorname{Matrix}\left(n, n, \mathbb{R}\right)) , \\{}0<L \land L<U \land 3\le m \land 3\le n \land n\le k \land \operatorname{NormalEquations}\left(L, U, k, A\right) \implies \\{}\operatorname{det}\left(R\right)\neq0 \land \operatorname{det}\left(C\right)\neq0 \implies \operatorname{rank}\left(\operatorname{signedHooks}\left(k, R, A, C\right)\right)=3\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.signed_hooks_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product through three columns bounds the response rank above. The initial three rows and columns have a nonzero determinant, giving the lower bound. Invertible basis changes and the two nonzero diagonal sign and scale matrices preserve that rank.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.endpoint_tilt_factorization`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.signed_hooks_rank`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/InteriorEndpointTilt.signed_third_minor`
