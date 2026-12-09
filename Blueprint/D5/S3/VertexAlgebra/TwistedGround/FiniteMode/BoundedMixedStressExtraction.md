# Bounded Mixed Stress Extraction

## Abstract

Bounded Mixed Stress Extraction

**Theorem 1.1 (One shared ordered table for modes two, three and four).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedMixedStressExtraction.three_native_amplitudes_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedMixedStressExtraction.three_native_amplitudes_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H and D be complete complex Hilbert spaces, b a genuine Hilbert basis of H, and energy an arbitrary natural energy label on its index type. Degeneracies and infinitely many basis vectors are allowed. Fix 0<q<1, a natural J>16, a column map Z:D→H, a reflected target column BY, and native target columns LY(n) for n=2,3,4. On energy k the bounded collar C(j) acts by q^k times the standard positive character exp(2 pi i j k/J). Its negative selecting DFT gives F(e)=q^(-e)/J sum_j exp(-2 pi i e j/J) C(j). BoundedStressFilters proves the exact integer-exponent multiplier, positivity, contraction and norm(F(e)-P(e))≤q^J when e<J. The proof establishes absence of lower aliases before using natural subtraction.

Let E=centered(s,W) and T=centered(t,U), with positive real s,t. Assume E is self-adjoint, norm(E)≤1/s and norm(T)≤1/t. These are the bounded outputs of the native and independently reflected flows, rather than an assertion that one flow is a conjugate of the other. Put Y=P(4)Z. The quantitative assumptions are norm(Z)≤C, norm(EY-BY)≤kB s^2, norm(BY)≤bB, norm(P(4+3n)TY-LY(n))≤kA t^2 C0, and norm(LY(n))≤l(n) C0. A separate bound norm(Y)≤C0 is unnecessary for this theorem, since only the displayed column bounds enter its proof. It imposes no finite-dimensionality or nonsingularity assumption on D or its column Grams.

Define the common table V(i,j,k,sigma,tau)=Z* C(i) W(sigma) C(j) U(tau) C(k) Z, indexed by three ZMod J coordinates and two Boolean signs. It has exactly 4 J^3 elements. The readout for mode n is the sum of this table against the literal ordered product of filter weights at shells 4,4+3n,4 and centered-difference weights. In normalized notation that coefficient is -sigma tau q^(-(12+3n)) exp(-i(4 theta_i+(4+3n) theta_j+4 theta_k))/(4 s t J^3). Distributivity identifies this sum exactly with Z* F(4) E F(4+3n) T F(4) Z; no noncommuting operators are reordered. All three readouts use the identical input table; the middle selecting character and deheating factor q^(-e), with e=4+3n, change.

If each supplied table matrix differs in operator norm from its exact value by at most eta, the theorem proves, simultaneously for n=2,3,4, that the readout differs from BY* LY(n) by at most 3 C^2 q^J/(s t) + kB s^2 (l(n)+kA t^2) C0 + bB kA t^2 C0 + eta q^(-(12+3n))/(s t). The three filter replacements each cost C^2 q^J/(s t). Only afterward does adjointness give Y*E=(EY)*, allowing the reflected error on the bra and the native error on the ket. No domain condition for the reflected generator on LY(n) is used. The noise estimate is Banach-valued: scalar entry errors and matrix operator errors are distinct instantiations, with independently supplied eta.

For the intended original Q134 application, retain the full cut (H30 tensor H12) fusion over the four joining algebras P123, Q243, P142, Q134 with (K01 tensor K23). At Q134, H30 is opposite/right and K23 ordinary/left. Z must contain the two actual attached E/T columns including the entangled spectator; its adjoint is the adjoint of the whole column map. One must supply their attachment-domain membership, unnormalized norms and coherent readouts (H1); the original integer grading N=3(H_p+H_o), marked angular collars and calibrated native modes including n=4 (H2); the actual independently reflected Q134 flow, its weak-field identification and column moment bounds bB,kB with its scalar lift (H3); a holomorphic mixed-germ enclosure for any pointwise localization (H4); the ordered complex split-collar table and its certified noise bound (H5); and the original finite-energy reflected covariance and common marked four-join comparison for subsequent inverse sewing (H6).

The theorem proves the conditional bounded extraction certificate. It does not construct or evaluate the original physical cap, supply the missing original columns or measurements, prove the charged four-join identification, localize the smeared field to a point, recover a coordinate or invert a bottom Gram. The abstract Hilbert space is unrestricted, so a spectator can be retained as part of H; no separate tensor-invariance theorem is asserted. No external novelty is claimed for finite character orthogonality or diagonal heat multipliers.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedMixedStressExtraction.three_native_amplitudes_certificate`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters](BoundedStressFilters.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressOrdered](BoundedStressOrdered.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressSamples](BoundedStressSamples.md)
