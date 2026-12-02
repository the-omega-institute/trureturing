# Finite zero packets and discrete square mean

## Abstract

Finite ordinate packets, harmonic drift and discrete mean-square norms.

**Definition 1.1 (The Cayley amplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.a`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.a` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every real height t, a(t) is the reciprocal of one half plus i times t.

**Definition 1.2 (The Cayley frequency).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.q`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.q` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every real height t, q(t)=1-a(t).

**Definition 1.3 (The conjugate-paired kernel).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.kernel`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, K(n,t)=2 Re(a(t) q(t)^n).

**Definition 1.4 (Inclusive finite packets).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.packet`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.packet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a positive-ordinate spectrum S, real T and natural n, p(S,T,n) is the finite sum of m(j) K(n,gamma(j)) over all ordinates gamma(j)<=T.

**Definition 1.5 (The smooth zero-count main term).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.mainTerm`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.mainTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real t, M(t)=t/(2 pi) times (log(t/(2 pi))-1).

**Definition 1.6 (The derivative of the smooth count).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.mainDensity`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.mainDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real t, Mprime(t)=log(t/(2 pi))/(2 pi). This equals the derivative of M at every positive height.

**Definition 1.7 (The inclusive counting discrepancy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.error`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.error` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S and real t, E(S,t)=N(S,t)-M(t). The count includes the upper endpoint.

**Definition 1.8 (The strict-tail discrepancy remainder).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.remainder`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.remainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, real U and natural n, R(S,U,n)=-E(S,U) K(n,U)-integral_(U,infinity) E(S,t) dK(n,t)/dt dt. The integration domain excludes U.

**Definition 1.9 (The finite smooth head).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.smoothHead`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.smoothHead` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real U and natural n, J(U,n) is the oriented integral from zero to U of K(n,t) Mprime(t).

**Definition 1.10 (The harmonic centering discrepancy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.drift`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.drift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural n, r(n)=(H(n)-H(floor(n/2))-log 2)/2.

**Definition 1.11 (The discrete square mean).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanSquare`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.meanSquare` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real sequence f and natural N, Q(f,N)=sum_(0<=n<N) f(n)^2/N. For N=0 the sum is empty and Q(f,0)=0.

**Definition 1.12 (The finite sample vector).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.sample` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real sequence f and natural N, the sample vector in Euclidean N-space has coordinate f(n) at every n<N.

**Definition 1.13 (The root mean square).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real sequence f and natural N, the root mean square is the Euclidean sample norm divided by sqrt(N). Its value at N=0 is zero.

**Theorem 1.14 (Nonnegativity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root mean square is nonnegative for every real sequence and every natural sample size.

**Theorem 1.15 (The root mean square squares to the square mean).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real sequence f and natural N, the square of its root mean square equals Q(f,N), including N=0.

**Theorem 1.16 (Addition of sample vectors).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_add`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real sequences f and g and every natural N, sampling f+g gives the sum of their sample vectors.

**Theorem 1.17 (Subtraction of sample vectors).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real sequences f and g and every natural N, sampling f-g gives the difference of their sample vectors.

**Theorem 1.18 (The finite mean-square triangle inequality).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_add_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_add_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real sequences f and g and natural N, the root mean square of f+g is at most the sum of the two root mean squares.

**Theorem 1.19 (The reverse triangle inequality).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_reverse_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_reverse_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real sequences f and g and natural N, the absolute difference of their root mean squares is at most the root mean square of f-g.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.a`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.drift`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.error`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.kernel`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.mainDensity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.mainTerm`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_add_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_reverse_triangle`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanNorm_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.meanSquare`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.packet`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.q`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.remainder`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_add`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.sample_sub`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Core.smoothHead`
- Dependency: [D5/S3/Analytic/Oscillation/OrdinateCounting](../../../Analytic/Oscillation/OrdinateCounting.md)
