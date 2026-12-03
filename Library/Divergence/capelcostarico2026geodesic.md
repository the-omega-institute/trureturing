---
bibkey: capelcostarico2026geodesic
authors: Ángela Capel; Pablo Costa Rico
year: 2026
title: Geodesic Quantum f-Divergences
doi: null
url: https://arxiv.org/abs/2608.15833v1
claim: Equations (52), (59), (62), (63) and (357) give the geodesic modular action, the divergence, its commuting reduction and the three ordered CMI deficits.
strata_touched:
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoGeodesicModular
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoGeodesicContinuity
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoReverseGeodesicCMI
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoReverseGeodesicCMICovariance
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoForwardGeodesicDensity
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoForwardGeodesicBoundary
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoForwardGeodesicCMI
  - D5/S3/Quantum/Information/GeodesicCMI/CapelCostaRicoForwardGeodesicCommonSequence
license: citation-only
triage: anchor
---

# Geodesic quantum relative entropy and conditional mutual information

## Verified locator

[arXiv:2608.15833v1](https://arxiv.org/abs/2608.15833v1).

Equation (52) acts on Hilbert–Schmidt matrices by left multiplication by the
first matrix to the power $1-t$ and right multiplication by its $t$-th power
conjugated by the inverse square root of the reference. Equation (59) evaluates
the spectral function on the reference square root. Equation (63) takes
$f(z)=z\log z$, and (62) gives the commuting reduction. The base definitions in
Lean are in `CapelCostaRicoGeodesicModular`.
[Eqs. (52)–(63)](https://arxiv.org/html/2608.15833v1#S3.E52)

Equation (357) uses the ordered pair $(\rho_{ABC},\rho_{AB}\otimes\tau_C)$ and
its images under $\operatorname{Tr}_A$ for the one-sided forward deficit. The
two-sided forward deficit chooses $\tau_C=\rho_C$. The reverse deficit swaps
the arguments in both divergences.
[Eq. (357)](https://arxiv.org/html/2608.15833v1#S8.E357)

## Implications of the preprint

For the reverse modulus clause of Open questions 6, fix $0<q<1/2$ and a
faithful reference $\tau_C=\operatorname{diag}(u,1-u)$ in (381)–(384).
Set $e=1-x$ and $e'=1-x^2$ in the two binary laws. Both marginals agree,
their trace distance is $q(x-x^2)$, and the reverse value at $e'$ minus the
value at $e$ is $(u/2)\log(1/x)+O(x)$. The other logarithm in (384) is
regular at $e=1$ for this $q$. The calculation applies for every $t\in[0,1]$
and a choice of eigenbasis for any faithful qubit reference. Tensoring a fixed
faithful qubit $B$ leaves the quantities and distance the same. The repository's
diagonal parity family supplies a correlated three-qubit example with all three
pair marginals fixed throughout, and local unitary covariance transports it
to the native coordinates of the reference.
[Eq. (384)](https://arxiv.org/html/2608.15833v1#S8.E384) ·
[Proposition 4.3](https://arxiv.org/html/2608.15833v1#S4.Thmdefinition3) ·
[Issue #32390](https://github.com/the-omega-institute/trureturing/issues/32390)

For the forward fixed-conditioning clause, Theorem 10.16 and its faithful
regularization provide pairs with a balanced classical label. Rename the
signal $A$ and the label $C$, and tensor an independent fixed faithful state on
a new $B$. Equation (357) and tensor additivity from Proposition 4.3 give both
forward values as $D^t(\omega_{CA}\Vert\pi_C\otimes\omega_A)=
\log 2-H_t^\downarrow(C\mid A)_\omega$, with $\pi_C=I/2$. The inherited
conditional-entropy gap rules out a modulus at fixed $B$ for each $0<t\le 1$.
The $AC$ marginal in that reduction carries the varying two-qubit input.
[Open questions 6](https://arxiv.org/html/2608.15833v1#S12.I1.i6) ·
[Theorem 10.16](https://arxiv.org/html/2608.15833v1#S10.Thmdefinition16)

## Matched-marginal extension

Issue #32416 asks for a single sequence of faithful three-qubit pairs that
agree on all two-body marginals within each pair, with $AC$ and $BC$ equal to
$I/4$ throughout and with trace distance tending to zero. The common $AB$
marginal varies across the sequence. Both signed forward gaps tend to $\log 2$
for every fixed $0<t\le 1$, with one-sided reference $I/2$. Lemma 10.14,
equation (593), gives the rank-one antecedent for the boundary value, and
Proposition 4.6, equation (123), gives the common-flag rule in the paper.
Remark 3.5 gives the supported first-argument regularization. The Lean route
uses a global projection calculation and compact-interval regularization.
[Lemma 10.14](https://arxiv.org/html/2608.15833v1#S10.Thmdefinition14) ·
[Proposition 4.6](https://arxiv.org/html/2608.15833v1#S4.Thmdefinition6) ·
[Remark 3.5](https://arxiv.org/html/2608.15833v1#S3.Thmdefinition5) ·
[Issue #32416](https://github.com/the-omega-institute/trureturing/issues/32416)

## Data processing above order two

Section 12, Open problem 2 asks whether geodesic Rényi divergences of order
above two obey data processing at any fixed interior interpolation parameter.
Theorem 6.2 and Corollary 6.3 cover the power family through order two.
Theorem 5.3 concerns the dependence on the interpolation parameter for a
fixed pair of states.

An independently checked analytic proof gives, for every order above two
and every interpolation parameter in the closed unit interval, faithful
states on two qubits for which tracing out a classical flag strictly
increases the divergence. The proof uses a negative second variation of
an inverse power on a trace-normalized affine slice and the common-flag
identity in Proposition 4.6. The proof and the precise scope are recorded
with the formalization request. [Open problem 2](https://arxiv.org/html/2608.15833v1#S12.I1.i2) ·
[Proof and request #1013](https://github.com/the-omega-institute/trureturing-requests/issues/1013)

## Fixed-parameter generators

For each $t\in[0,1]$, universal finite-dimensional data processing for a
generator with finite $f(0+)$ holds exactly when it is operator convex.
For $t<1$, the necessity extends to
$f(x)-\ell(x)=o(x^{-t/(1-t)})$ at either endpoint for some affine $\ell$.
At $t=1$ it holds without a growth condition. An intact scalar block
transfers data processing to unnormalized positive matrices. Flag
erasure and the spectral formula then give the operator Jensen
inequality by isolating a row.

For $\beta>1$, the inverse power $f(x)=x^{-\beta}$ has universal data
processing exactly at $t=\beta/(\beta+1)$. There it is the sandwiched
Rényi trace with arguments reversed. At every other parameter a
two-dimensional Jensen violation gives a faithful $5\to3$ channel
counterexample. The unrestricted interior class remains open.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7295581624)

Universal data processing also restricts the growth of singular
generators. For $1/2<t<1$, write $q=1/(1-t)$. The generator must satisfy
$f(x)=c x^{-(q-1)}+O(x^{-q/2})$ as $x\downarrow0$, for a unique
$c\ge0$. Within the data-processing class, $c=0$ is equivalent to
operator convexity. The proof bounds the trace norm of the difference
of two matrix Jensen gaps by choosing the eigenspaces of the first
state, then tests the $(1,3)$ entry in a three-dimensional family.
For $t<1/2$ it gives $f(x)=O(1/x)$ at zero, and at $t=1/2$ it gives
$O(x^{-1}(1+|\log x|)^2)$.
[Growth bounds and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7297371739)

At $t=3/4$, the generator $A x^{-3}+B x^{-2}+C x^{-1}$ has universal
data processing for faithful states whenever $A>0$,
$B\in\mathbb R$, and $C\ge (1+1/\sqrt 2)B^2/(4A)$. The quartic
sandwiched Schatten contraction gives a discriminant inequality for
the data-processing differences. A positive resolvent integral
controls the quadratic coefficient, yielding the stated bound.
For $B\ne0$ the residual after subtracting $A x^{-3}$ grows as
$B x^{-2}$ at zero and fails operator convexity. This attains the
residual exponent at $t=3/4$. The full fixed-parameter classification
and Lean verification remain open.
[Quartic proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7297691265)

For $B\leq0$, the same bound on $C$ is necessary. At $B<0$, take the
second variation at $S=-(B/4A)R$ for an arbitrary Hermitian direction.
Writing $d=B^2/(16A)$, universal data processing forces contraction
of the quadratic form with kernel
\[
\kappa(x)=\frac{C-4d}{2}(x^{-1/4}+x^{-3/4})-2d\,x^{-1/2}.
\]
After normalization, Petz's classification makes this a positive
operator monotone decreasing kernel. A small reciprocal contribution
can ensure strict positivity at the commuting boundary. The principal
analytic continuation at $-1$ has upper-half-plane imaginary limit
$2d-(C-4d)/\sqrt{2}$, which must be nonpositive by the Löwner–Stieltjes
representation. This recovers the exact threshold
$C\geq(4+2\sqrt{2})d$. For $B=0$, commuting perturbations at small
positive proportionality give $C\geq0$. For $B>0$, flag erasure on
two-dimensional matrices gives the necessary bound $C\geq B^2/(4A)$.
The optimal bound on the positive side remains open.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7301806885)

## Ordered sandwiched deficits at the positive endpoint

For $B>0$ at $t=3/4$, the candidate threshold $C=B^2/(4A)$ is
equivalent to a comparison for the sandwiched Schatten trace
functional
\[
Q_p(R,W)=\operatorname{Tr}
   \left(R^{-(p-1)/(2p)} W R^{-(p-1)/(2p)}\right)^p .
\]
Writing the input value minus the channel output value as $\Delta$,
the required inequality is $\Delta Q_4(R,W)\ge 2\Delta Q_2(R,W)$
for all faithfully supported pairs $W\ge R>0$. The substitution
$W=R+S$ and a trace expansion at the lower endpoint give this
equivalence because the linear trace terms cancel.

The joint Hessian of the cubic term is positive semidefinite at
every commuting faithful pair, including in directions that
perturb both arguments. Simultaneous diagonal phase invariance
reduces the Hessian to scalar and two-dimensional blocks. The
two-dimensional coefficients admit a polynomial square
decomposition. Any negative joint Hessian at the endpoint must
therefore occur at a noncommuting pair. The positive threshold
remains open.
[Ordered-pair equivalence and Hessian proof](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7304823132)


For Jensen gaps with mutually commuting reference matrices and
ordered signals $W_i\ge R_i>0$, the comparison holds with constant
$2+8\sqrt{2/11}$ in place of 2. The signals may fail to commute with
the references. Expanding along a reference direction that commutes
with its base gives a quadratic form in each pair of eigenspaces
of the sandwiched signal. A positive tensor-order comparison
bounds the order-two curvature, and the resulting two-variable
determinant is a square at this constant.

The sharp constant is 6 for channels whose output pair commutes,
and also for Jensen gaps on a common reference ray. In the
commuting-output case the Araki–Lieb–Thirring inequality compares
the cubic term with the sandwiched order-three trace power. The
difference between the two quadratic terms is a commutator square.
For each fixed channel and faithful reference, the comparison
with constant 2 holds in an explicit ordered neighborhood of
$W=R$. The radius comes from the least positive eigenvalue of the
order-two contraction defect and exact Petz recovery on its kernel.
The unrestricted endpoint remains open.
[Proof and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7306535333)

## Exact obstructions to three endpoint proof reductions

Write \(D=R^{1/4}\), \(T=R^{-3/8}(W-R)R^{-3/8}\geq0\) and
\[
U=\operatorname{Tr}T^4,\quad V=\operatorname{Tr}DT^3,\quad
P=\operatorname{Tr}D^2T^2,\quad M=\operatorname{Tr}DTDT.
\]
The ordered endpoint is equivalent to
\(\Delta U+4\Delta V+4\Delta P\geq0\). Including every positive
rescaling of \(W-R\) makes this equivalent to the one-sided estimate
\(\Delta V\geq-\sqrt{\Delta U\,\Delta P}\).

The trace function \(F_D(X)=\operatorname{Tr}X^4-2\operatorname{Tr}DXDX\)
can decrease along a positive direction at \(X>D\).
A rational two-dimensional certificate takes
\(X=\operatorname{diag}(2,1)\),
\(D=\frac1{16}\begin{pmatrix}27&-4\\-4&11\end{pmatrix}\)
and \(Z=(1,-3)^{\mathsf T}(1,-3)\).
Its increment at \(X+Z/1000\) is
\(-264997/800000000\).

The nonnegative correction \(P-M=\frac12\|DT-TD\|_2^2\)
can increase under a faithful measure-and-prepare channel.
An explicit two-dimensional example has input correction zero,
output correction nine and positive endpoint deficit \(12879\).
Even the separate sandwiched power contractions at every real
order \(p\geq1\) for a chosen pair of experiments do not imply
the endpoint comparison. An exact classical certificate has
\(\Delta Q_2=1\) and \(\Delta Q_4=7/29\). A positive-part
test excludes a common positive trace-preserving map for those
experiments. The common-channel endpoint remains open.
[Exact certificates and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1013#issuecomment-7368329580)
