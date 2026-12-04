---
bibkey: he2025operatorconvexity
authors: Kerry He, James Saunderson, and Hamza Fawzi
year: 2025
title: Operator convexity along lines, self-concordance, and sandwiched Rényi entropies
doi: 10.1007/s10107-025-02314-0
url: https://arxiv.org/abs/2502.05627v1
claim: Conjecture 6.2 in arXiv v1, renumbered Conjecture 1 in the journal article, proposes the sharp compatibility parameter (2 alpha - 1)/3 for the sandwiched trace function in every finite dimension.
strata_touched:
  - D5/S3/Quantum/Matrix/HsfCubicRadial
  - D5/S3/Quantum/Matrix/RpowPencilTaylor
  - D5/S3/Quantum/Matrix/HsfBalancedSpectralCertificate
  - D5/S3/Quantum/Matrix/HsfBalancedCfcBridge
license: citation-only
triage: anchor
---

# Sandwiched trace compatibility

For positive definite complex Hermitian matrices, the source considers

\[
\Psi_\alpha(X,Y)
=\operatorname{Tr}\!\left[
  \left(Y^{(1-\alpha)/(2\alpha)}X
        Y^{(1-\alpha)/(2\alpha)}\right)^\alpha
\right].
\]

The conjecture covers every positive integer dimension and every
\(\alpha\ge2\). In directional derivative form, for Hermitian directions
with \(X\pm H,Y\pm K\succeq0\), its proposed sharp estimate is
\(|g'''(0)|\le(2\alpha-1)g''(0)\), where
\(g(t)=\Psi_\alpha(X+tH,Y+tK)\).
The journal article's Proposition 3 proves the scalar result and its
sharpness; Conjecture 1 asks for the matrix extension.

The repository's `HsfCubicRadial` proves the normalized polynomial-trace
estimate at \(\alpha=3\): for Hermitian \(A,B\) with
\(A\pm B\succeq0\), the actual function
\(f(t)=\operatorname{Re}\operatorname{Tr}[(A+tB)^3]/(1+kt)^2\)
satisfies \(f''(0)\ge0\) and
\(|f'''(0)|\le(1+4|k|)f''(0)\). Over \(|k|\le1\), the least
uniform constant is 5. Its proof is repository-derived and allows
noncommuting matrices. Its physical radial application takes
\(K=kY\), \(S=Y^{-1/3}\), \(A=SXS\), and \(B=SHS\).
For positive definite \(X,Y\) and Hermitian \(H\) with
\(X\pm H\succeq0\), positive-scalar CFC scaling identifies the original
trace function with \(f\) near zero. Thus its actual second and third
derivatives satisfy the same bound, including singular endpoints.
General second-variable directions remain outside this radial application;
other exponents are outside the existing FORMAL module scope, although the
analytic radial extension below covers every real \(\alpha\ge2\).

## Analytic radial extension (external measure theorem; not formalized)

Let \(X,Y>0\) be finite-dimensional complex Hermitian matrices,
\(\alpha\ge2\) be real, \(H=H^*\) with \(X\pm H\succeq0\),
and \(K=kY\) with \(|k|\le1\)
\(\bigl(Y\pm K\succeq0\bigr)\), and put
\(s=(1-\alpha)/(2\alpha)\),
\(A=Y^sXY^s\), and \(B=Y^sHY^s\). Then \(A>0\),
\(A\pm B\succeq0\), and for \(|t|<1\)
\[
g(t)=(1+kt)^{1-\alpha}\operatorname{Tr}(A+tB)^\alpha.
\]
Heinävaara, *Tracial Joint Spectral Measures*, arXiv:2310.03227v1,
Theorem 1.4 and the power identity following it, supplies a positive
measure \(\mu_{A,B}\) with
\(\operatorname{Tr}(A+tB)^\alpha
=\alpha(\alpha+1)\int|a+tb|^\alpha\,d\mu_{A,B}(a,b)\).
Lemma 1.6 gives half-plane support for a positive first coordinate, and
Proposition 3.8(1) gives the basis-change pushforward. Applying these to
\(A\), \(A+B\), and \(A-B\) yields the support containment
\(a\ge|b|\) \(\mu_{A,B}\)-almost everywhere. This is containment; no literal
equality with the whole cone is claimed.

For each \(\alpha\), push this measure forward with the weight \(a^\alpha\):
\[
\nu_\alpha(E)=\alpha(\alpha+1)\int_{a>0}a^\alpha
  1_E(b/a)\,d\mu_{A,B}(a,b),\qquad
\nu_\alpha([-1,1])=\operatorname{Tr}A^\alpha.
\]
The measure is finite because its mass is \(\operatorname{Tr}A^\alpha\);
no unweighted finiteness of \(\mu_{A,B}\) is assumed. The resulting
\(\nu_\alpha\) is alpha-indexed; no single measure for different exponents
is asserted. Therefore
\[
g(t)=\int_{[-1,1]}(1+tu)^\alpha(1+kt)^{1-\alpha}\,d\nu_\alpha(u).
\]
On every compact subinterval of \((-1,1)\), the integrand and its first
three derivatives are uniformly bounded (also for noninteger \(\alpha\) and
\(\alpha=2\)); dominated differentiation gives \(g\in C^3((-1,1))\).
Writing \(q_u(t)=(1+tu)^\alpha(1+kt)^{1-\alpha}\), scalar differentiation gives
\[
q_u''(0)=\alpha(\alpha-1)(u-k)^2,\qquad
q_u'''(0)=q_u''(0)\bigl[(\alpha-2)u-(\alpha+1)k\bigr].
\]
Consequently, including singular endpoints and zero Hessian,
\[
g''(0)\ge0,\qquad
|g'''(0)|\le[(\alpha-2)+(\alpha+1)|k|]g''(0)
\le(2\alpha-1)g''(0).
\]
If \(g''(0)=0\), positivity of the integral forces \(u=k\)
\(\nu_\alpha\)-almost everywhere, hence \(g'''(0)=0\). This is an
analytic consequence of the external measure theorem. The measure
prerequisite and this all-alpha corollary have no Lean proof here; arbitrary
independent \(H,K\) and the full HSF conjecture remain OPEN.

The current formal library extends this record with a separate, explicitly
scoped two-level supplier. `D5/S3/Quantum/Matrix/RpowPencilTaylor` proves
for an arbitrary finite-dimensional positive definite complex Hermitian center
`Y` and Hermitian direction `K` that the actual CFC cube-root pencil is smooth
near zero (`contDiffAt_cubeRoot`), that its first three
factorial-normalized jets satisfy the ordered noncommutative cubic recurrences
(`cubeRoot_jet_recurrences`), and that the actual two-thirds power is smooth
(`contDiffAt_twoThirds`) with the corresponding ordered jet formula
(`normalized_twoThirds_jet`). Its fixed spectral-coordinate interface
(`cubeRoot_jet_spectral`) has strictly positive entrywise divisors, including
repeated eigenvalues; it does not assume commutation, a spectral floor, or a
derivative premise.

`D5/S3/Quantum/Matrix/HsfBalancedSpectralCertificate` supplies the finite
weighted PSD Gram certificate for the displayed two-level frame. The two
diagonal blocks may have arbitrary finite multiplicities and the off-diagonal
block is an arbitrary rectangular complex matrix, subject to positivity of the
full block direction. The diagonal blocks are therefore consequences of this
single full-block PSD hypothesis, not independent arbitrary-PSD inputs.
Singular directions and `r=1` are included, and the certificate keeps all
matrix multiplication orders. Its `supplier_of_cubic_recurrence` theorem is
the repository's balanced cubic algebraic certificate, not a claim about an
arbitrary spectrum.

`D5/S3/Quantum/Matrix/HsfBalancedCfcBridge.actual_twoLevel_supplier` consumes
the actual CFC jets and gives the stated weighted inequality in that supplied
two-level frame. Its
`D5/S3/Quantum/Matrix/HsfBalancedCfcBridge.transported_twoLevel_supplier`
version permits only the supplied finite reindexing, unitary conjugation, and
common positive scaling of the center and direction. It does not extract a
frame from a bare eigenvalue-count premise and does not provide nonunitary
congruence or arbitrary PSD diagonal blocks outside the displayed hypothesis.
There is no formal three-level or arbitrary-spectrum theorem here, and this
library update does not claim the full all-`alpha` HSF conjecture, a novelty
result, or an official open-problem resolution. The primary HSF source and
the original radial `alpha=3` exposition above remain the citation anchor.

## Probability transform derivative bounds

`D5/S3/Analytic/Probability/ResolventPowerThirdOrder` proves a separate
scalar analytic ingredient. For an arbitrary probability measure, a measurable
real random variable `R` in `[0,1]` almost everywhere, and
`K(s) = integral (1 + R*s)^(-1)`, define
`G(s) = (1 + a*s)^(q+1) * K(s)^q` using real powers.
`powerCurve_derivatives` identifies the actual second and third iterated
derivatives at zero with their first-three-moment formulas, for every real
`a` and `q`. `powerCurve_third_order` proves, for `a` in `[0,1]` and `q>0`,
that `G''(0)>=0`, that `G'''(0)<=(q-1)*G''(0)` when `q>=1`, and that
`G'''(0)<=0` when `q<=1`.

The proof differentiates the actual integral under a uniform kernel bound,
then uses variance bounds and integrals of nonnegative weighted squares.
It assumes neither differentiability nor finite support; singular laws,
endpoint atoms and zero curvature are included. A Dirac law at zero with
`a=1` attains the supercritical coefficient `q-1`.
These are formal probability bounds. The Stieltjes representation of the
actual noncommuting matrix pencil, its rank-one matrix transfer, and the
full HSF conjecture remain separate unproved obligations here. No literature
priority or open-problem resolution is claimed for this module.

## Verified locators

- arXiv:2502.05627v1, Conjecture 6.2 and the preceding scalar discussion.
- DOI 10.1007/s10107-025-02314-0, Proposition 3 and Conjecture 1.
- arXiv:2310.03227v1, Theorem 1.4 and its power identity, Lemma 1.6, and Proposition 3.8(1).

These sources identify the target, scalar predecessor, and analytic radial
measure implication. This note does not establish bibliographic priority or
exclude a later resolution.

## Commuting relative denominator and radial numerator

Keep the actual trace curve \(g(t)\) and the four endpoint
conditions above. For \(\alpha\ge2\) write
\(p=1-1/\alpha\) and \(S=Y^{-1/2}KY^{-1/2}\).

If \([S,Y]=[S,X]=0\), then
\[
 |g'''(0)|\le[(\alpha-2)+(\alpha+1)\|S\|]g''(0),\qquad
 g''(0)\ge0 .
\]
The numerator direction \(H\) may couple distinct eigenspaces
of \(S\). After normalizing \(Y\), write the sandwich as a
commuting affine trace-power baseline plus the perturbation
\(t(I+tS)^{-p/2}(B-AS)(I+tS)^{-p/2}\), where
\(A=Y^{-p/2}XY^{-p/2}\) and \(B=Y^{-p/2}HY^{-p/2}\).
The divided-difference Hessian weights have logarithmic
derivatives between \(-\lambda_{\max}(S)\) and
\(-\lambda_{\min}(S)\). The trace-pencil measure bounds the
remaining cubic. If \([S,H]=0\), the older radial-denominator
theorem already applies on each \(S\)-eigenspace.
[Trace-pencil measure](https://arxiv.org/abs/2310.03227v1)
· [Identity-center cubic checkpoint](https://github.com/the-omega-institute/trureturing/pull/23635)

If \(H=0\), the denominator center and its direction may
be arbitrary and noncommuting. For every real \(\alpha\ge2\),
\[
 g''(0)\ge0,\qquad
 |g'''(0)|\le \frac{3\alpha}{2}\,g''(0)
                \le(2\alpha-1)g''(0).
\]
The isospectral pencil \(P(t)=X^{1/2}(Y+tK)^{-p}X^{1/2}\)
has a positive resolvent integral. Set \(A=P(0)\) and
\(E=A^{(\alpha-2)/2}\). Sector bounds and the Herglotz
representation give a positive scalar resolvent measure on
\([-1,1]\) for the auxiliary trace
\(\operatorname{Tr}[(EP(t)E)^{1/p}]\).
The two normalized gradients agree, cancelling the third-order
matrix coefficient. The normalized Hessian weights are reciprocal
hyperbolic divided differences times a common positive factor.
Their difference controls the remaining mixed derivative.

For \(H=hX\), joint degree-one homogeneity gives the cubic
coefficient \((3\alpha/2)(1+|h|)+3|h|\). This implies the
conjectured coefficient whenever
\(|h|\le(\alpha-2)/(3\alpha+6)\).
The earlier direct resolvent estimate supplies another coefficient
and slope interval in the initial proof.
[All-exponent proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7329891042)
· [Earlier proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1201)

The full conjecture with independent \(H,K\) remains open.

## Proportional centers with independent directions

Suppose \(X=cY\) with \(c>0\). For all real \(\alpha\ge2\)
and every finite dimension, let \(h=X^{-1/2}HX^{-1/2}\)
and \(k=Y^{-1/2}KY^{-1/2}\). Then
\[
 |g'''(0)|\le[(\alpha-2)\|h-k\|+3\|k\|]g''(0),
 \qquad g''(0)\ge0 .
\]
Under the endpoint conditions this gives the sharp conjectured
coefficient \(2\alpha-1\) for independent \(H,K\), including
noncommuting directions. The center normalization \(c=1\) gives
\(g''(0)=Q_Y(H-K)\), where
\(Q_Y(U)=D_X^2\Psi_\alpha(Y,Y)[U,U]\).

Joint convexity and degree-one homogeneity imply the
subadditivity inequality
\[
 \Psi_\alpha(Y+P+sU,Y+P)
 \le \Psi_\alpha(Y+sU,Y)+\operatorname{Tr}P\qquad (P\succeq0).
\]
Equality at \(s=0\) gives \(Q_{Y+P}(U)\le Q_Y(U)\).
The degree \(-1\) scaling of \(Q_Y\) then controls its
derivative along \(K\) by \(\|k\|Q_Y\).
The moving-center Taylor formula isolates this derivative with
factor three, and the trace-pencil measure controls the remaining
pure cubic. The case \(H=X,K=-Y\) attains the sharp coefficient.
[Frank–Lieb, Proposition 3](https://arxiv.org/abs/1306.5358)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7330500472)

The same relative-norm bound holds under a common orthogonal
decomposition for \(X,Y,K\) when, in each block, either
\(X_j=c_jY_j\) or \(K_j=k_jY_j\). The direction \(H\) can
couple different blocks. For the moving-center expansion, let
\(J_j=c_jK_j\) in a proportional block and \(J_j=k_jX_j\)
in a radial block. Along \((X+tJ,Y+tK)\) the trace is affine
and its numerator gradient is constant. Subadditivity has
exact contact with the corresponding positive block increments,
so the Hessian comparison applies to the full perturbation
\(H-J\), including its off-diagonal blocks.
[Direct-sum proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7330585287)

## A strict qubit bound for commuting denominator pencils

Let \(X,Y>0\) and \(H,K\) be complex Hermitian \(2\times2\)
matrices with \(X\pm H,Y\pm K\succeq0\) and \([Y,K]=0\).
Set \(A=Y^{-1/3}XY^{-1/3}\), \(B=Y^{-1/3}HY^{-1/3}\),
and \(S=Y^{-1/2}KY^{-1/2}\). Write \(a,b\) for the eigenvalues
of \(A\) and \(k_-\le k_+\) for those of \(S\). For
\(g(t)=\Psi_3(X+tH,Y+tK)\), the commutator gives the lower bound
\[
 (2+3\|S\|)g''(0)-|g'''(0)|
 \ \ge\
 \frac{7(a^2+3ab+b^2)}{36(a+b)}
 (k_+-k_-)\|[A,S]\|_{\mathrm F}^2 .
\]
Here \(\|\cdot\|\) is the operator norm and
\(\|\cdot\|_{\mathrm F}\) is the Frobenius norm.
Commuting \(Y,K\) reduce the entire curve to the identity
denominator center. The existing qubit theorem supplies the uniform
coefficient \(5\). Keeping two positive summands of the existing
Gram decomposition gives the displayed strictness estimate.
[Identity-center qubit theorem](https://github.com/the-omega-institute/trureturing/pull/23154)
· [Proof and exact examples](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7333245619)

With distinct ratios, positive-curvature equality in
\(g'''(0)\le5g''(0)\) forces \(A,B,S\) to be simultaneously
diagonal. Up to swapping the two coordinates,
\(S=\operatorname{diag}(-1,k_+)\) and
\(B=\operatorname{diag}(a,bk_+)\) in that basis.
Reversing both directions gives the negative equality case.
An explicit strictly feasible noncommuting family approaches
the uniform coefficient \(5\). A second exact example has a
negative signed gap for the off-diagonal trace term on its own
and a positive signed gap for the full trace.
[Equality analysis and rational checks](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7333245619)

## Two noncommuting qubit compatibility results at order three

Let X,Y be positive definite Hermitian qubit matrices and retain the
four original endpoint inequalities. For α=3 the sharp inequality
|g‴(0)|≤5g″(0) holds when H=hX, K=κY+K₀, and in a diagonal basis of Y,
K₀ is purely offdiagonal with Re(X₀₁ conjugate((K₀)₀₁))=0.
Writing ρ=|(K₀)₀₁|/√(Y₀₀Y₁₁), projective homogeneity yields the
stronger coefficient |h−κ|+4ρ+3|κ|. This case allows pairwise
noncommuting X,Y,K.

The same sharp inequality holds for simultaneously diagonal X,Y with
arbitrary feasible diagonal entries of H, purely offdiagonal K, and
Re(H₀₁ conjugate(K₀₁))=0. The exact ordered cubic recurrence and
tensor Bernstein/SOS certificate prove the inequalities at the original
PSD endpoints, including singular endpoints and zero curvature. The
qubit Cayley–Hamilton identity is g=T³−3DT with
T=Tr((X+tH)(Y+tK)^(−2/3)) and
D=det(X+tH)/det(Y+tK)^(2/3). General qubit directions remain open.
[Exact proofs and independent mathematical audit](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7403182375)

## Sharp alpha=3 bound for commuting qubit centers and arbitrary numerator phase

For all positive definite commuting Hermitian two-by-two centers X,Y, a
Hermitian K with zero diagonal in a common eigenbasis, and any Hermitian
H satisfying the four original positive-semidefinite endpoint constraints,
the sharp derivative bound is |g'''(0)| <= 5 g''(0). Singular endpoints and
zero curvature are included. A sixteen-block rational Gram identity in
the original numerator endpoint matrices establishes both signed gaps,
with 88 strictly positive exact LDL pivots and an elementary extension to
the remaining complex phase coordinate. The independent review recomputed
the actual ordered matrix jets and verified the full rational identity.
Unequal denominator diagonal slopes, noncommuting centers and general
dimensions remain open.
[Proof, rational certificate and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1201#issuecomment-7404593536)
