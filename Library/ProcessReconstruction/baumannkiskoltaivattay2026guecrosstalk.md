---
bibkey: baumannkiskoltaivattay2026guecrosstalk
authors: Attila Baumann, Zsolt Kis, János Koltai, and Gábor Vattay
year: 2026
title: "Multiphoton classical shadow tomography in noisy linear-optical networks: Adjoint-tower inversion and coherent crosstalk"
doi: 10.48550/arXiv.2612.03989
url: https://arxiv.org/abs/2612.03989v1
claim: "Theorem 2 diagonalizes the Gaussian unitary ensemble crosstalk map on the adjoint tower. Proposition 6 proves strict positivity for two modes and leaves all-strength positivity for three or more modes open."
strata_touched:
  - D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence
license: citation-only
triage: anchor
---

# When Gaussian crosstalk preserves a visible shadow sector

In the n-photon experiment on M modes, the noise map multiplies the k-th
adjoint-tower sector by εₖ(M,σ), independently of n ≥ k. The noisy frame
eigenvalue is the ideal frame eigenvalue times this scalar. Thus positivity
of εₖ preserves visibility of the sector whenever the ideal frame has
nonzero eigenvalue there. On that sector the inverse gains a factor 1/εₖ.
[Baumann et al., §V.2](https://arxiv.org/html/2612.03989v1#S5.SS2)

The adjoint sector k=1 satisfies ε₁(M,σ)>1/[20(M²−1)] for every M ≥ 2
and every real σ.
Every sector in three modes has a strictly positive multiplier at every real
noise strength. For M=4, exact certificates cover ranks through 10, and
for M=5 they cover ranks through 5. At each fixed M≥4, possible failures
outside these certificates are confined to a finite range of ranks. The adjoint bound uses Okuyama's
finite-dimensional GUE spectral form factor.
[Okuyama, Eqs. (9), (20)](https://arxiv.org/abs/1811.09988)

## Strict positivity in the adjoint sector for every number of modes

Let H have the variance-one GUE eigenvalue density proportional to exp(−Σ λ_i²/2) Δ(λ)². Set x=σ². For k=1, the trace on the adjoint summand of the conjugation representation is |Tr exp(iσH)|²−1. Hence, writing K_M(x)=E|Tr exp(i√x H)|²,

```
ε_1(M,σ) = [K_M(x)−1]/(M²−1).
```

Okuyama's finite GUE form factor gives K_M(x)=e^(−x) S_M(x)²+C_M(x), where S_M=L_(M−1)^(1), C_M(0)=0, and

```
C_M′(x) = e^(−x) Σ_(j=0)^(M−1) L_j(x)².
```

The derivative follows from Eq. (20) with t²/M=x, the Laguerre derivative identity and the diagonal Christoffel–Darboux formula. Thus C_M is increasing. The one-point identity is Eq. (9). [Finite GUE form factor, Eqs. (9), (20)](https://arxiv.org/abs/1811.09988)

### Uniform Laguerre comparison

Set y=Mx and write

```
p_M(y) = exp(−y/(2M)) L_(M−1)^(1)(y/M)/M,
d_M(y) = exp(−y/M) Σ_(j<M) L_j(y/M)²/M.
```

The associated Laguerre equation gives
`(y²p_M′)′+(y−y²/(4M²))p_M=0`, with p_M(0)=1 and p_M′(0)=−1/2.
From L_j′=−Σ_(i<j)L_i and Σ_(j<M)L_j=L_(M−1)^(1), direct differentiation
gives d_M′=−p_M². Also d_M(0)=1 and C_M(y/M)=∫₀ʸ d_M(t) dt.

The limiting solution for the coefficient a=0 of
`(y²p′)′+(y−ay²)p=0` is p_∞(y)=Σ_(r≥0)(−y)ʳ/[r!(r+1)!].
On [0,3] its alternating degree-three lower bound is
Q(y)=1−y/2+y²/12−y³/144. The derivative of Q is
−[(y−4)²+8]/48, so Q(y)≥Q(3)=1/16. At M=2 the explicit solution is
p₂(y)=exp(−y/4)(1−y/4).

For two parameters a≥b, the regular solutions both start at 1 and satisfy

```
[y²(p_a′p_b−p_b′p_a)]′ = (a−b)y²p_ap_b.
```

The bracket vanishes at zero. On the initial interval where both
solutions are positive, p_a/p_b is nondecreasing and starts at 1.
Comparison with p_∞ rules out a first zero of p_M on [0,3], since at
such a zero continuity would give p_M≥p_∞≥1/16. Comparison with p₂ then
gives p_∞≤p_M≤p₂ on the whole interval. Integrating d_M′=−p_M² yields
d_M≥d₂ and hence C_M(y/M)≥C₂(y/2) there.

For the tail y≥3, monotonicity of C_M gives K_M(y/M)≥C₂(3/2).
Since C₂(x)=2−(2+x²)e^(−x), the degree-six Taylor lower bound
exp(3/2)>4585/1024 yields C₂(3/2)−1>233/4585>1/20.

On [0,3], K_M(y/M)=M²p_M(y)²+C_M(y/M). Therefore

```
K_M(y/M)−1 ≥ 1−(2+y²/4)e^(−y/2)+4Q(y)²
            ≥ P(y) = 1−(2+y²/4) T₆(y)+4Q(y)²,
T₆(y) = Σ_(j=0)^6 (−y/2)ʲ/j!.
```

The second inequality uses the sign of the Taylor remainder. In the
degree-eight Bernstein basis in z=y/3 the coefficients of P are

```
3, 15/8, 9/8, 9/14, 1539/4480, 6051/35840, 1419/17920,
2049/40960, 1131/20480.
```

Their minimum is 2049/40960>1/20. The basis sums to one on [0,1],
so K_M(y/M)−1>1/20 on both intervals, yielding the claimed bound.
In particular an inverse on an otherwise visible adjoint sector
amplifies by less than 20(M²−1) relative to the ideal inverse.

## Exact certificates for additional finite ranks

The character in Proposition 6 is |h_k(e^(iσλ))|²−|h_(k−1)(e^(iσλ))|². A weight m∈Z^M of sum zero and positive mass s=Σ_i max(m_i,0) occurs in this difference with multiplicity binom(k−s+M−2,M−2) when s≤k. This counts common occupations in the two complete homogeneous monomials, followed by subtracting the k−1 count. For independent N(0,1) random variables X_i the Gaussian shift formula yields

```
E_GUE exp(iσ m·λ) =
    e^(−x ||m||²/2) E[Δ(X+iσm)²]/(M! ∏_(j=0)^(M−1) j!).
```

The denominator is E[Δ(X)²] by the monic Hermite norms. The shifted expectation is a polynomial in x whose coefficients follow from the elementary Gaussian moments. Enumerating the weights up to permutation gives the exact real exponential polynomial for dim(V_k) ε_k. Its rate-zero coefficient is positive.

On every finite interval [a,b], write x=a+(b−a)u and 0≤u≤1. Enclose e^(−a) by rational bounds from the positive Taylor series for e^a and a geometric bound on its remainder, then round outwards to dyadics and raise to each integer rate. For rate d, multiply the lower endpoint enclosure by the degree-14 Taylor polynomial for exp(−d(b−a)u). The uniform error is bounded by the enclosure width plus the lower enclosure times [d(b−a)]^15/15!. Multiplying by the absolute coefficient sum of the shifted polynomial and summing yields a certified common error. Subtract it from the constant coefficient of the polynomial approximation. Positive Bernstein coefficients certify the interval. The terminal tail uses the monotonicity of each x^j exp(−d x) beyond x≥j/d and compares the sum of the absolute estimates to the rate-zero coefficient. This proof works directly with the actual observation eigenvalues.

## Higher-rank positivity and inverse amplification

### Fixed positive noise in any number of modes

Fix M ≥ 3 and σ₀ > 0. All sectors of sufficiently
large rank are positive simultaneously for all |σ| ≥ σ₀.
Uniformly over |σ| ≥ σ₀, k^(M-1) epsilon_k converges to (M-1)!/2 times the wrapped GUE difference density at
the identity, normalized with respect to probability Haar measure.

Write Y = (lambda_i-lambda_M)_{i<M}. Integrating out lambda_M leaves
the positive-constant multiple

```text
p(y) = const Delta(y,0)² exp[-(sum y_i²-(sum y_i)²/M)/2].
```

Write Φ for its rapidly decreasing Fourier transform. For sigma>0 let
g_sigma be the density of sigma*Y modulo 2pi relative to probability Haar.
Thus g_sigma(0)=sum_{m in A_{M-1}} Phi(sigma m), where the Fourier
argument uses the first M−1 coordinates of the sum-zero weight m.
The lift (2pi/sigma)(1,2,...,M−1) contributes strictly positive density
at zero because its coordinates and 0 are all distinct. The nonzero Fourier coefficients
are Gaussian times polynomial. For sigma>=sigma0 their absolute values
are uniformly bounded by a fixed summable Gaussian on the lattice,
even after multiplication by s = half the l1 norm. In particular
g_sigma(0)->1 at large sigma and it has a uniform positive minimum
on [sigma0,infinity).

Use H_k=binom(k+M-1,M-1), B_k=H_k-H_(k-1).
The character has dimension B_k(H_k+H_(k-1)). Its weight m of positive
mass s<=k has multiplicity w_k(m)=binom(k-s+M-2,M-2), zero otherwise.
[Baumann et al., §V.2 and Appendix C](https://arxiv.org/html/2612.03989v1#S5.SS2)
For s<=k the quotient w_k/B_k is prod_{j=1}^{M-2}(1-s/(k+j)).
Therefore |1-w_k/B_k| <= (M-2)s/(k+1) for all m, also when s>k.
Consequently

```text
|(H_k+H_(k-1)) epsilon_k - g_sigma(0)|
  <= (M-2)/(k+1) sum_m s |Phi(sigma m)|.
```

This proves the uniform positivity statement and the stated asymptotic equivalent.

### Eventual all-strength positivity in three modes

In three modes there is a finite K0 such that epsilon_k(3,sigma)
is strictly positive for every k>=K0 and all real sigma.
The proof rules out a sequence of nonpositive values at unbounded rank.

Write K=k+1 and t=K sqrt(x). At x=0 positivity is immediate. If x stays
away from zero along a subsequence, the fixed-positive-noise estimate applies. Assume x->0.
First suppose t stays bounded and pass to a subsequence t->t_*.
V_k is the U(3) representation of highest weight (k,0,-k) with dimension
K³. Weyl's formula has numerator with weights (K,0,-K) and denominator
with weights (1,0,-1). Divide by K³ and let sigma=t/K for each fixed
distinct eigenvalue triple lambda. The Weyl denominator asymptote and
the Harish-Chandra–Itzykson–Zuber integral give

```text
lim chi_k(exp(i sigma H))/K³
  = integral_{U(3)} exp(i t_* Tr(H U diag(1,0,-1) U*)) dU.
```

[Itzykson and Zuber](https://doi.org/10.1063/1.524438)

For t_*=0 the formula holds by continuity of the HCIZ function and
the denominator divided by its Vandermonde limit. More explicitly at
finite t the ratio is this orbit integral at t times the inverse of the
product of sinc(sigma(lambda_i-lambda_j)/2) over pairs. The normalized
character has absolute value at most 1, allowing dominated convergence.
For fixed U the centered Gaussian Tr(H U diag(1,0,-1) U*) has variance 2,
since the covariance of the variance-one GUE on the real Hermitian
space with Hilbert–Schmidt inner product is the identity. Therefore
epsilon_k -> exp(-t_*²)>0.

It remains to handle x->0 and t->infinity. Let m=(a,b,-a-b), s=max_i |m_i|
and let r_2,r_3 be the second and third largest of the absolute weights.
Let R_K(m)=(r_2-K)_+ + (r_3-K)_+. Use the exact identity

```text
(K-s)_+ = K + sum_i [(|m_i|-K)_+-|m_i|/2] - R_K(m).
```

Here sum_i |m_i|/2=s, and sum_i (|m_i|-K)_+=(s-K)_++R_K.
Write g_x(theta)=g_{sqrt x}(theta,0) and F_a=sum_b Phi(sqrt x*(a,b,-a-b)).
The Fourier series of g_x is sum F_a exp(i a theta), and its
coefficients are real and even. All three coordinate marginals give
the same summation by permutation invariance. Define

```text
J(f) = (1/(2pi)) integral_{-pi}^pi (f(0)-f(theta))/(1-cos theta) dtheta
```

for smooth even periodic f. The identity J(cos(a theta))=|a| follows from the Fejér kernel integral. As (|a+K|+|a-K|)/2=K+(|a|-K)_+,

```text
J(g_x)=sum |a|F_a,
J(cos(K theta)g_x)=K g_x(0)+sum (|a|-K)_+ F_a.
```

Thus the unnormalized numerator decomposes exactly as

```text
K³ epsilon_k = B_K(x) - sum_m R_K(m) Phi(sqrt x*m),
B_K(x) = K g_x(0) + (3/(2pi)) integral
  (1/2-cos(K theta)) (g_x(theta)-g_x(0))/(1-cos theta) dtheta.
```

This uses J(cos(K theta))=K to move the value at zero into the displayed
positive first term.

The integral over the torus density slice is positive in the regime under discussion.
For a fixed dimensional constant C>0, on [0,2pi],

```text
g_x(theta)=C x^-4 sum_{ell,n in Z}
  z² (v²-z²/4)² exp(-z²/(4x)-v²/(3x)),
z=2pi n, v=theta+2pi ell-z/2.
```

Terms with n=0 vanish. The least exponent is pi²/x, attained for
(n,ell)=(1,0),(-1,-1) at theta=pi. Both terms have v=theta-pi
and z²(v²-z²/4)² -> 4pi^6. Define A_x(theta)=(g_x(theta)-g_x(0))/(1-cos theta).
The functions

```text
  x^4 exp(pi²/x) A_x(pi+sqrt(x) u)
supported on |u|<=pi/sqrt(x) converge in L1(du) to
  4 C pi^6 exp(-u²/3).
```

Choose any fixed
0<delta<pi/2. On [delta,2pi-delta], the two least-exponent terms after
rescaling are bounded by a constant times exp(-u²/3), and converge
pointwise by the formula. All other terms and g_x(0) are bounded by
C' x^-N exp[-(pi²+eta)/x] uniformly there for some N and eta>0.
Indeed for |n|>=2 the z term alone gives 4pi² and for |n|=1 and
other ell the distance |v| is at least pi. The bounds on the lattice
sum follow by retaining half the excess in the exponent, to bound
the polynomial moments on x<=1 by a fixed summable Gaussian in
(ell,n). At theta=0 all |n|=1 lifts have |v|>=pi.
On the intervals within delta of 0 mod 2pi all lifts with |n|=1
instead have |v|>=pi-delta. Two derivatives in theta then satisfy the
same exponential-gap bound with a larger polynomial prefactor, by
termwise differentiation of the Gaussian. Evenness and periodicity
give g_x'(0)=0. Taylor's theorem and 1-cos theta >= c theta² there
bound A_x by the same exponential-gap estimate. The integrals of
all exponential-gap errors after rescaling are O(x^-N' exp(-eta/x)).
Finally the least-exponent central limit constant is (2*4C pi^6)/2.
This proves the L1 claim.

The integral of A_x has positive leading order, proportional to
x^-7/2 exp(-pi²/x). Its oscillatory integral against cos(K theta)
is little-o of that order, uniformly along K sqrt(x)->infinity:
after theta=pi+sqrt(x)u, the oscillatory factors are bounded by 1,
the L1 error goes to zero, and the Gaussian Fourier transform
at t tends to zero. This proves B_K(x)>0 eventually.

The remaining corner sum is strictly negative for K and t sufficiently
large, uniformly without restricting x=t²/K². Write u=m/K,
q'=||u||²/2, and D'=prod_{i<j}(u_i-u_j)². The exact Fourier
polynomial for M=3 is

```text
Phi=e^(-t² q') [1-3t² q'+(3/2)t^4 (q')²-t^6 D'/12].
```

On R_K>0 at least two |u_i| exceed 1. The minimum of q' on the
closed region with two |u_i|>=1 is 1, attained only at permutations
of (1,-1,0). At each minimizer D'=4. By compactness there is a fixed
delta'>0 such that D'>=2 whenever R_K>0 and q'<=1+delta'.
On this region the bracket is <=-c t^6 for large t. Pick eta'>0
so that all lattice points m=(K+r,-K-s,s-r) with
eta' K/2<=r,s<=eta' K have q'<=1+delta'/4, and eta'<1/2.
Their contribution is at most -c' K³ t^6 exp[-(1+delta'/4)t²]:
there are >=c'' K² such points for large K, each with R_K>=eta'K/2.
The other terms with q'<=1+delta' are nonpositive. For q'>1+delta',
discard the negative polynomial terms and use R_K<=K sum_i |u_i|.
For t>=1,

```text
e^(-t² q') <= e^(-(1+delta'/2)t²) e^[-q'+(1+delta'/2)].
```

The sum over the lattice of e^-q' times the resulting fixed-degree
polynomial in |u| is O(K²). This follows by summing over unit boxes in
(a/K,b/K), or by elementary one-dimensional Gaussian sum bounds.
Accordingly the entire possible positive contribution is
O(K³ (1+t^4) exp[-(1+delta'/2)t²]), asymptotically smaller than the
displayed negative contribution. This proves the sign of the corner
sum. Together with B_K(x)>0 it contradicts a nonpositive sequence.

The quantitative bounds below extend the three-mode conclusion to every rank.
At fixed positive noise the inverse amplification is asymptotic to
2 k^(M−1)/[(M−1)! g_sigma(0)] on any sector visible in the ideal frame.

### Exponential inverse amplification at three-mode weak noise

Let K=k+1 and take σ²=c/K with c>0. There are two positive leading
contributions to the three-mode multiplier, uniformly for c in compact
subsets of (0,∞).

```text
εₖ(3,√(c/K)) = A(c) exp(−cK) (1+o(1))
             + B(c) √K exp(−π²K/c) (1+o(1)),
A(c) = 2c³ exp(−2c) / [(1−exp(−c))² (1−exp(−2c))],
B(c) = π^(13/2) / [2 c^(7/2)].
```

Thus −log(εₖ)/K tends to min(c,π²/c). The corner sum gives the
dominant term for fixed c<π. For fixed c≥π, the one-coordinate
integral gives the dominant term. At c=π the exponential rates
coincide and the integral carries the additional factor √K.
When the ideal frame eigenvalue is nonzero, the sector survives and
the noise-induced inverse amplification grows exponentially in K.

For the corner sum in the preceding proof, first consider exactly two
coordinates with |mᵢ|>K. They have opposite signs. There are six
ordered choices for their positions. In each choice write the weights
as (K+r,−K−s,s−r), with integers r,s≥1 and |r−s|≤K. Then
R_K=min(r,s) and q=K²+K(r+s)+r²−rs+s². For fixed r,s the normalized
summand has the following limit.

```text
K^(-3) exp(cK) R_K Φ(√(c/K) m)
    → −(c³/3) min(r,s) exp(−c(r+s)).
```

The discriminant of m/K tends to 4, and only its cubic Gaussian
term survives the K^(-3) factor. After removing exp(−cK), each
summand is bounded by a polynomial in r+s times exp(−a(r+s)),
where a is the minimum c of the compact interval. This majorant
and the individual uniform limits justify summation. If all three
absolute coordinates exceed K, two have the same sign and the
third exceeds 2K in magnitude. Then q≥3K². Bound the entire polynomial in absolute value and split
the Gaussian as exp(−2cK) times a summable Gaussian in m/K on this
region. The result is negligible after multiplying by K^(-3) exp(cK). Summing the six leading corner limits gives A(c),
using min(r,s)=Σ_(j≥1) 1_(r,s≥j) to evaluate the two geometric sums.

For the one-coordinate integral, the unordered eigenvalue density
is normalized by 12(2π)^(3/2). Integrating out λ₃ in the difference
coordinates contributes √(2π/3). Converting to probability Haar
measure on the torus contributes (2π)². Hence the alias formula in
the preceding proof has C=π/(6√3). Its scaled L1 limit yields

```text
∫ A_x(θ) dθ ~ 4 C π^6 √(3π) x^(-7/2) exp(−π²/x).
```

The cosine integral is negligible uniformly since K√x=√(cK)
tends uniformly to infinity. A nonzero density term at the origin
requires two nonzero distinct integer lifts ℓ,n. These satisfy
ℓ²−ℓn+n²≥3. Their exponential rate is at least 4π²/x, so
K g_x(0) is negligible as well. The integral in B_K has coefficient
3/(4π) after the cosine term is removed. Substituting C and x=c/K
and dividing by K³ gives the stated B(c).

## All-strength positivity at every rank in three modes

For k>=1 put K=k+1 and x=σ². In the notation of Baumann et al.,
arXiv:2612.03989v1, let Φ_x(m) be the Fourier transform of the
variance-one GUE eigenvalues at sqrt(x)m for m=(a,b,-a-b).
Write s=max_i |m_i|, q=||m||²/2, and Δ(m)=prod_(i<j)(m_i-m_j).
The exact three-mode character numerator is

```text
K³ ε_k(3,σ) = sum_m (K-s)_+ Φ_x(m),
Φ_x(m)=exp(-xq)[1-3xq+3(xq)²/2-x³ Δ(m)²/12].
```

The preceding character computation establishes these identities.
The rational certificates below cover ranks through 25. It remains to prove strict positivity for
K>=27. At x=0 the normalized multiplier equals one.

### Weak noise and bounded scaled strength

Put t=K sqrt(x) and suppose t<=3, so x<=1/81. The Weyl formula for
highest weight (k,0,-k) and the HCIZ formula express the normalized
character as the orbital integral of exp(i t Tr(H U D U*)) times
the reciprocal of J_x(H)=prod_(i<j) sinc(sqrt(x)(λ_i-λ_j)/2),
where D=diag(1,0,-1). The identity holds off the zero set of the
denominator and suffices on the truncated ball below. The scalar
part of H drops out of both factors, so use its traceless part G.
The eight independent Hilbert-Schmidt coordinates of G are
standard normals. Thus Y=||G||_F²/2 has the Gamma(4,1) law.

Let b_n be the coefficients of (sqrt(z)/sin(sqrt(z)))³.
These coefficients are nonnegative by the Euler product for sine,
b_1=1/2, and sum_n b_n=(1/sin(1))³<2 since sin(1)>=5/6.
Expand J_x(G)^(-1)=sum_n x^n P_n(G) near x=0. The coefficients
P_n are symmetric polynomials in the eigenvalues, hence polynomials
in the matrix entries. On Y<=81 the argument squared of every
sinc factor is at most xY<=1. The truncation through n=8 has error
at most 2 (xY)^9. In the integral over this ball, unitary invariance
allows replacing the orbital integral by exp(i t Tr(G D)).

Over the entire Gaussian, the polynomial integral satisfies

```text
E[exp(i t Tr(GD)) P_n(G)] = exp(-t²) E P_n(G+i tD).
```

This follows by differentiating the Gaussian characteristic function
in the traceless real coordinates. For A=G+i tD, each absolute
squared eigenvalue difference is at most 2||A||_F² by unitary Schur
triangularization and |λ_i-λ_j|²<=2(|λ_i|²+|λ_j|²).
Since ||A||_F²=||G||_F²+2t², comparison of the coefficients of the
three reciprocal sinc series gives
|P_n(A)|<=b_n(Y+t²)^n. Thus the full polynomial integral differs
from exp(-t²) by at most exp(-t²) times

```text
13/162 + 2 sum_(2<=n<=8) E[(Y+9)^n]/81^n < 3/20.
```

The error from the truncated Taylor expansion on Y<=81 is at most
2 E[Y^9]/81^9. On Y>81 use the bound one on the actual normalized
character and the polynomial coefficient majorant. Markov's
inequality with exp(Y/2) bounds this additional error by

```text
exp(-81/2) * 16 * (2 + 2 sum_(1<=n<=8) 2^n E[Y^n]/81^n).
```

The sum of these two absolute errors is less than 10^(-8).
Here E[Y^n]=(n+3)!/6. Since exp(-t²)>=exp(-9)>10^(-4), positivity
follows. The rational certificate at the end of this proof checks the constants.

### Counting the opposite-sign pairs

For x>0 let g_x be the density, relative to probability Haar measure
on the two-torus, of sqrt(x)(λ_1-λ_3,λ_2-λ_3) modulo 2π.
Write g(θ)=g_x(θ,0) for the slice. The exact decomposition proved
above gives

```text
K³ ε_k = K g(0) + (3/(2π)) int (1/2-cos(Kθ))
           (g(θ)-g(0))/(1-cos θ) dθ - C_K,
C_K = sum_m R_K(m) Φ_x(m),
R_K(m)=(r_2-K)_++(r_3-K)_+,
```

where r_2,r_3 are the second and third largest absolute weights.
On a sum-zero triple the coordinate of largest absolute value
has opposite sign to the other nonzero entries, with ties allowed
when the third entry is zero. Therefore R_K is the sum, over
opposite-sign pairs, of the minimum of their positive excesses
(|m_i|-K)_+. By permutation symmetry this yields the identity
over the entire corner, including triples with all three entries
larger than K in magnitude,

```text
C_K = 6 sum_(r,s>=1) min(r,s) Φ_x(K+r,-K-s,s-r).
```

### Strict sign of the corner sum

On the line r+s fixed put p=K+(r+s)/2 and d=(r-s)/2. The weight
triple is (p+d,-p+d,-2d). Then q=p²+3d² and Δ²=4p²(p²-9d²)².
Put P=xp² and Z=xd². The Gaussian polynomial in Φ_x is

```text
f(P)+(-9+9P+6P²) Z+(27/2-27P) Z²,
f(P)=1-3P+(3/2)P²-P³/3.
```

The factor exp(-P) is constant on the line. The remaining measure
on d is a discrete Gaussian exp(-3xd²) on Z or Z+1/2 multiplied
by the nonnegative cutoff (p-K-|d|)_+. Multiplication by a decreasing
function of |d| can only decrease the mean of d², by the two-copy
covariance inequality.

For a=3x and 0<a<=3/2, Poisson summation gives the second moment
of the full integer or half-integer discrete Gaussian. Put b=π²/a,
a shift h in {0,1/2}, and T(b)=1+2 sum_(m>=1) cos(2πmh) exp(-b m²).
Logarithmic differentiation gives x E[d²]=1/6+(b/3)T'(b)/T(b).
For b>=b0=2π²/3, bound b m² exp(-b m²) by b0 m² exp(-b0 m²),
and bound the denominator from below by 1-2 sum_(m>=1) exp(-b0 m²).
Replacing exp(-b0 m²) by exp(-b0 m) in those bounds yields a uniform
upper bound strictly below 1/5. The certificate uses a rational
lower bound for b0, which preserves both bounds by monotonicity.
For x>=1/2, the full discrete Gaussian E[d²] is decreasing in x
because its derivative is minus three times the variance of d².
It is therefore at most 2/5, so x E[d²]<=4/5 for x<=2.

On these lines P>=9. Then the coefficient of Z is positive and
the coefficient of Z² is negative. For x<=1/2 the mean of the
polynomial is at most

```text
-4/5-6P/5+27P²/10-P³/3 <0 for P>=9.
```
For x>=1/2, K>=27 gives P>=K²/2>=27. The mean is at most

```text
-31/5+21P/5+63P²/10-P³/3 <0 for P>=27.
```
Each line is strictly negative. Hence C_K<0.

### A uniform lower bound for the torus slice

Use v=θ-π in [-π,π] and a=1/(3x), so a>=1/6. From the explicit
periodized squared Vandermonde density, factor out its positive
constant 8 Cπ^6 x^(-4) exp(-π²/x), where C=π/(6 sqrt(3)).
The resulting function of v is

```text
F(v)=sum_(n>=1) exp[-3π²(n²-1)a] sum_(l in Z)
         P_n(u) exp(-a u²),
P_n(u)=n² (u²/π²-n²)²,   u=v+π(1-n)+2πl.
```

Pairing n and -n is legitimate because their u lattices differ
by an integral translation. The two terms nearest the middle from
n=1 give f(v)+f(2π-|v|) with f(u)=(1-u²/π²)² exp(-a u²).
Let E(v)=F(v)-f(v)-f(2π-|v|). E(v) is nonnegative, even, smooth near
the two endpoints, and E'(π)=0. Indeed F is even and periodic,
and both selected terms have zero derivative at v=π. Moreover
F(π)=E(π), since the two selected terms vanish there.

After dropping an overall positive factor the integral to bound is

```text
int_(-π)^π (1/2-(-1)^K cos(Kv)) [F(v)-F(π)]/cos²(v/2) dv.
```

Set S=sqrt(π/a). For the middle term let
w(v)=(1-v²/π²)²/cos²(v/2). The cosine Euler product after removal
of the first factor gives w as a product of (1-v²/c_j)^(-2)
with c_j=(2j+1)²π², j>=1. As a function of v² it is increasing and
convex, so its chord from 0 to π² gives
1<=w(v)<=1+(16/π²-1) v²/π²<=1+v²/12.
The endpoint value 16/π² follows by taking the continuous limit.
The full Gaussian integral of cos(Kv) has ratio exp(-K²/(4a))
=exp(-3t²/4) to S. Let R(L)=S^(-1) int_(|v|>=L) exp(-a v²)dv.
Its elementary Mills estimate is exp(-aL²)/(L sqrt(πa)), decreasing
in a. Hence R(π)<0.086 and R(3π/2)<0.0074 by a>=1/6. Removing the
Gaussian tails costs at most (3/2)R(π)S, and w-1 costs at most
S/(48a)<=S/8 since 1/2-(-1)^K cos(Kv)>=-1/2. The middle term thus
contributes at least S times

```text
1/2-0.0012-1/8-(3/2)*0.086.
```

For the adjacent term write y=π-|v|, so its Gaussian argument
has absolute value π+y. Its polynomial divided by cos²(v/2)
is y²(2π+y)²/[π^4 sin²(y/2)]. Concavity of sine gives upper
bounds 25/8 on 0<=y<=π/2 and 9 on π/2<=y<=π.
For the first interval use sin(y/2)>=sqrt(2)y/π, and for the
second use sin(y/2)>=y/π. Multiplying by the Gaussian and using
the lower bound -1/2 on the integral's kernel, the loss is at most

```text
S*( (25/8)*0.086+(47/8)*0.0074 )/2.
```

It remains to bound the absolute integral of
(E(v)-E(π))/cos²(v/2). On |v|<=π/2 use 1/cos²(v/2)<=2.
On π/2<=|v|<=π use the mean value bound
|E(v)-E(π)|<=sup |E''| (π-|v|)²/2 and
cos²(v/2)>=((π-|v|)/π)². Thus the bound divided by S is at most

```text
(2/S) int_(|v|<=π/2) E(v)dv
+(2π/S) E(π)+(π³/(2S)) sup_(π/2<=|v|<=π)|E''(v)|.
```

For the n=1 part of the inner integral, the absolute Gaussian
arguments from the unselected lifts on v in [0,π/2] lie in
disjoint intervals contained in [2π,infinity). Reflect to obtain
the other half. Since (1-u²/π²)²<=u^4/π^4 there, the contribution
including 2/S is bounded by

```text
4 exp(-aL²)/(S π^4) *
  [L³/(2a)+3L/(4a²)+3/(8a³L)],  L=2π.
```
This uses two integrations by parts and the Mills bound.
Each summand decreases in a including its factor 1/S, so use a=1/6.

For n=1 at the endpoint, the remaining absolute arguments are
3π,5π,... each twice. The first term is bounded by
162 exp(-9aπ²). Subsequent terms have ratio at most
(5/3)^4 exp(-16aπ²)<1/1000. After dividing by S the same bound
decreases in a. For the n=1 outer derivative, the remaining
arguments in absolute value are bounded below by the sequence
(5/2+j/2)π, j>=0, in order. For u>=5π/2,

```text
|f''(u)| <= (12u²+4a²u^6) exp(-a u²)/π^4.
```
Indeed in the differentiated expression the positive part is
bounded by the displayed terms and the opposing term by
16a u^4 exp(-a u²)/π^4, which is smaller since au²>=4.
Each displayed monomial decreases in u and, after division
by S, decreases in a. At a=1/6 the ratio of consecutive upper
bounds is at most (6/5)^6 exp[-(11/4)π²/6]<1/25.
Sum the geometric bound for the outer supremum.

For n>=2, bound |P_n|, |P_n'| and |P_n''| by n^6 times

```text
(1+u²/π²)²,  4|u|(1+u²/π²)/π²,  12u²/π^4+4/π²,
```
respectively. When taking two derivatives of the Gaussian product,
use these three polynomial bounds and the factors 4a|u| and
4a²u²+2a for the derivative terms. For normalized sums divided by S,
the coefficient a^j sqrt(a) exp[-3π²(n²-1)a] decreases for a>=1/6
and 0<=j<=2. Also exp(-a u²)<=exp(-u²/6), so use a=1/6 throughout.
On any lattice u in u0+2πZ, sum exp(-u²/12)<=2. To see this,
take a closest point with |u|<=π, then bound the other points in
pairs by distances (2l-1)π, l>=1, and sum the resulting geometric
majorant. Using r^j exp(-r/12)<=(12j/e)^j gives

```text
sum_u |u|^(2j) exp(-u²/6) <= 2 (24j/5)^j, 0<=j<=3,
```
with 0^0=1 and e>5/2. Substitution gives 6 for the value bound
and 24 for the second derivative bound, each before multiplication
by n^6 exp[-3π²(n²-1)/6]. This last series for n>=2 is bounded
by ν=64 exp(-3π²/2)/(1-1/10000), using the ratio bound
(3/2)^6 exp(-5π²/2)<1/10000.
For the inner integral and endpoint terms together use 24πν/S
at a=1/6, and for the outer derivative use 24ν/S at a=1/6.

The rational certificate give a total
remainder below 0.051 S. The factor 1/2-(-1)^K cos(Kv) costs at
most another factor 3/2 on this remainder. The difference between
the middle contribution, adjacent loss and remainder is greater than
S/100. Thus the integral is positive. Since Kg(0)>=0 and C_K<0,
the multiplier is positive on this whole region.

### Strong noise

A signed shell estimate covers the entire strong-noise region.
Write S_s=sum_(m: max |m_i|=s) Φ_x(m) for the hexagonal shell.
Put A=sum_m Φ_x(m)>0, which is the periodized density at zero
by Poisson summation. Let U=sum_(s>=1) s S_s. Then

```text
K³ ε_k = K A-U+sum_(s>=K)(s-K) S_s.
```

There are 6s points on shell s, with 3s²/4<=q<=s² and Δ²<=4q³.
For s>=3 and x>=2, y=xq>=12, so |Φ_x|<=y³ exp(-y)/2.
Monotonicity of y³ exp(-y) for y>=3 and of
x³ exp[-((3/4)s²-1)x] for x>=2 gives

```text
exp(x) sum_(s>=3) s|S_s| <= sum_(s>=3) (81/8)s^8 exp(2-3s²/2)<7/10.
```
The series bound uses ratio at most (4/3)^8 exp(-21/2)<1/1000.

Set p(y)=1-3y+3y²/2-y³/3 and r(y)=1-3y+3y²/2. The first two shells
are S_1=6 exp(-x)p(x) and S_2=6 exp(-3x)r(3x)+6 exp(-4x)p(4x).
For x>=2, p is decreasing and at most -5/3. Also
exp(-2x)r(3x)<=37 exp(-4)<37/54 by differentiation.
For K>=3 bound the absolute completion tail by the shell bound
and drop the negative p(4x) term in U. This gives

```text
K³ ε_k > (10-12*37/54-7/5) exp(-x) > 0.
```
The rank k=1 is included in the earlier proof.

Together with the k≤25 certificates, these ranges prove
ε_k(3,σ)>0 for every k>=1 and real σ, in the original normalization.

### Rational bounds for the three-mode proof

Save the following block as `exact_constants.py` and run `python3 -B exact_constants.py`.

```python
from fractions import Fraction as Q
from math import comb, factorial

pi_lo = Q(314159, 100000)
pi_hi = Q(314160, 100000)

def arctan_bounds(x):
    lower = sum((-1)**n * x**(2*n+1) / (2*n+1) for n in range(8))
    return lower, lower + x**17 / 17

# Machin's formula and the alternating arctangent series.
a_lo, a_hi = arctan_bounds(Q(1, 5))
b_lo, b_hi = arctan_bounds(Q(1, 239))
assert pi_lo < 16*a_lo - 4*b_hi
assert 16*a_hi - 4*b_lo < pi_hi
sqrt_six_pi_lo = Q(4341, 1000)
assert sqrt_six_pi_lo**2 < 6 * pi_lo

def exp_lower(x):
    return sum(x**n / factorial(n) for n in range(45))

def exp_neg_upper(x):
    return 1 / exp_lower(x)

# The truncated inverse-sinc expansion on the traceless Gaussian.
def gamma_moment(n):
    return Q(factorial(n + 3), 6)

def shifted_moment(n):
    return sum(comb(n, i) * 9**(n - i) * gamma_moment(i) for i in range(n + 1))

relative = Q(13, 162) + 2 * sum(shifted_moment(n) / 81**n for n in range(2, 9))
remainder = 2 * gamma_moment(9) / 81**9
tail = exp_neg_upper(Q(81, 2)) * 16 * (
    2 + 2 * sum(2**n * gamma_moment(n) / 81**n for n in range(1, 9))
)
assert relative < Q(3, 20)
assert remainder + tail < Q(1, 10**8)
e_upper = sum(Q(1, factorial(n)) for n in range(5)) + Q(1, 100)
assert e_upper < Q(11, 4) and e_upper**9 < 10**4
assert exp_lower(Q(1)) > Q(5, 2)

# The integer and half-integer theta variance bound at 0 < a <= 3/2.
b = 2 * pi_lo**2 / 3
z = exp_neg_upper(b)
assert 1 - 2 * z / (1 - z) > 0
error = (2 * b * z / 3) * (1 + z) / (1 - z)**3 / (1 - 2*z/(1-z))
assert Q(1, 6) + error < Q(1, 5)

# All slice integrals are compared to S = sqrt(pi/a), where a >= 1/6.
a = Q(1, 6)
# At the left endpoint S/(pi^2 a) is sqrt(6)/pi^(3/2).
sqrt_six_hi = Q(24495, 10000)
sqrt_pi_lo = Q(17724, 10000)
assert sqrt_six_hi**2 > 6 and sqrt_pi_lo**2 < pi_lo

def tail_ratio(multiple):
    return sqrt_six_hi / (multiple * pi_lo * sqrt_pi_lo) * exp_neg_upper(
        a * (multiple * pi_lo)**2
    )

assert tail_ratio(Q(1)) < Q(86, 1000)
assert tail_ratio(Q(3, 2)) < Q(74, 10000)
assert exp_neg_upper(Q(27, 4)) < Q(12, 10000)
assert (16 / pi_lo**2 - 1) / pi_lo**2 < Q(1, 12)
main_lower = Q(1, 2) - Q(12, 10000) - Q(1, 8) - Q(3, 2) * Q(86, 1000)
adjacent_loss = (Q(25, 8) * Q(86, 1000) + Q(47, 8) * Q(74, 10000)) / 2

# The n=1 lifts other than the middle and its adjacent lift.
lower = 2 * pi_lo
upper = 2 * pi_hi
inner_first = (
    4 / (sqrt_six_pi_lo * pi_lo**4)
    * exp_neg_upper(a * lower**2)
    * (upper**3 / (2*a) + 3*upper / (4*a**2) + 3 / (8*a**3*lower))
)
assert Q(6, 5)**6 * exp_neg_upper(Q(11, 4) * a * pi_lo**2) < Q(1, 25)
u = Q(5, 2) * pi_hi
outer_first = (
    (12*u**2 + 4*a*a*u**6) / pi_lo**4
    * exp_neg_upper(a * (Q(5, 2)*pi_lo)**2) / (1-Q(1, 25))
)
assert Q(5, 3)**4 * exp_neg_upper(16*a*pi_lo**2) < Q(1, 1000)
endpoint_first = 162 * exp_neg_upper(9*a*pi_lo**2) / (1-Q(1, 1000))

# The |n|>=2 lifts. Sum shifted Gaussian moments after splitting the exponent.
assert 1 + 2*exp_neg_upper(pi_lo**2/12)/(1-exp_neg_upper(2*pi_lo**2/3)) < 2
mom = [2] + [2 * Q(24*j, 5)**j for j in range(1, 4)]
assert mom[0] + 2*mom[1]/pi_lo**2 + mom[2]/pi_lo**4 < 6
assert (
    (4/pi_lo**2 + 2*a) * mom[0]
    + (12/pi_lo**4 + 20*a/pi_lo**2 + 4*a*a) * mom[1]
    + (18*a/pi_lo**4 + 8*a*a/pi_lo**2) * mom[2]
    + 4*a*a/pi_lo**4 * mom[3]
) < 24
assert Q(3, 2)**6 * exp_neg_upper(5*pi_lo**2/2) < Q(1, 10000)
nu = 64 * exp_neg_upper(3*pi_lo**2/2) / (1-Q(1, 10000))

inner_other = 2*pi_hi / sqrt_six_pi_lo * (endpoint_first + 12*nu)
outer = pi_hi**3 / (2*sqrt_six_pi_lo) * (outer_first + 24*nu)
assert inner_first + inner_other + outer < Q(51, 1000)
assert main_lower - adjacent_loss - Q(3, 2)*Q(51, 1000) > Q(1, 100)

# Strong-noise shell tail.
assert Q(4, 3)**8 * exp_neg_upper(Q(21, 2)) < Q(1, 1000)
assert Q(1000, 999) * Q(81, 8) * 3**8 * exp_neg_upper(Q(23, 2)) < Q(7, 10)
assert exp_lower(Q(4)) > 54
print("Exact rational bounds passed for the weak-noise expansion, theta variance, torus slice, and strong-noise shell tail.")
```

## Joint weak-noise and high-rank limits in any fixed number of modes

Fix M=n>=3, put
d=n-2, L=n(n-1)/2, K=k+(n-1)/2, x=sigma², c=Kx, and
gamma=n/(2 floor(n²/4)). All Gaussian covariances are variance one in
the real Hilbert-Schmidt coordinates as in the source.

For every fixed mode count n and all sufficiently large ranks, the
multiplier is strictly positive simultaneously over all real noise
strengths. More precisely, for x=c/K and c in any compact subset of
(0,∞), the two contributions have uniform equivalents.

```text
ε_k(n,√(c/K)) = A_n(c) exp(−cK) (1+o(1))
             + B_n(c) √K exp(−π²K/c) (1+o(1)),
A_n(c) = (c/sinh c) [c/(2 sinh(c/2))]^(2n−4),
B_n(c) = 2^(5−2n) π^(4n−11/2) c^(−(2n−5/2)).
```

Each error is relative to its own term. The inverse amplification has
logarithmic rate min(c,π²/c) per rank if the ideal sector is visible.
At c=π the two exponentials agree and the winding contribution
dominates by its factor √K. The contour estimate for the first
term is uniform on 0≤c≤b<π, with A_n(0)=1.

### The bounded Gaussian contour shift

Let rho_i=(n+1-2i)/2 and D=diag(1,0,...,0,-1). Write Lambda=k D+rho
as a traceless diagonal matrix. The representation in Proposition 6
has highest weight (k,0,...,0,-k). Weyl's character formula and the
Harish-Chandra–Itzykson–Zuber integral give the exact identity

```text
chi_k(exp(i sigma G))/dim(V_k)
 = I_sigma(G,Lambda)/J(sigma G),
I_sigma(G,Lambda)= integral_U exp(i sigma Tr(G U Lambda U*)) dU,
J(B)=prod_(i<j) sinc((lambda_i(B)-lambda_j(B))/2).
```

Use the traceless part G of H, because the central coordinate cancels.
Its n²-1 real coordinates in any orthonormal Hermitian basis are
independent standard normals. We may assume sigma>0 by symmetry.
Choose R with sqrt(2)b<R<sqrt(2)pi. Truncate to the ball ||G||<=R/sigma.
The character bound |chi_k|<=dim(V_k) bounds the omitted integral
by a polynomial in 1/sigma times exp(-R²/(2x)), using the Gaussian
radial tail. On the ball J has no zeros. Conjugation invariance of
the Gaussian, domain, and J permits replacing the orbital integral
by exp(i sigma Tr(G Lambda)) on this truncated domain.

Put E=Lambda/||Lambda|| and a=sigma||Lambda||. Decompose G=V+zE
orthogonally, so z is a real standard normal independent of V.
At fixed ||V||<=R/sigma the z interval is [-l,l],
l=sqrt(R²/x-||V||²). Shift this interval to [-l+ia,l+ia] by a
rectangular contour. On the contour the Hermitian part of
sigma(V+zE) has Frobenius norm <=R. The real part of each
eigenvalue lies between the smallest and largest eigenvalues
of the Hermitian part. Their difference is <=sqrt(2)R.
Thus each half-difference w has |Re w|<=R/sqrt(2)<pi.
On this strip, |sin w|²=sin²(Re w)+sinh²(Im w) implies
|sin w/w|>= sin(R/sqrt(2))/(R/sqrt(2))>0. Hence 1/J is
uniformly bounded there. It is holomorphic in z on the strip
containing the rectangle, using locally analytic eigenvalues
away from collisions and removable singularities at collisions.
The distinct eigenvalues of E give a nonzero leading coefficient
for the discriminant in z.
Symmetry makes the product single-valued across branch choices.

On a vertical edge z=±l+i eta, 0<=eta<=a, the Gaussian and
character exponential have modulus

```text
exp(-l²/2) exp(eta²/2-a eta) <= exp(-l²/2).
```
Multiplying by the transverse Gaussian gives exp(-R²/(2x)).
The transverse domain has polynomial volume in 1/sigma and the
vertical edge length a is O(1/sigma) for bounded c. Consequently

```text
epsilon_k = exp(-a²/2) E[1_(||G||<=R/sigma) / J(sigma G+i x Lambda)]
                + O(x^(-N) exp(-R²/(2x)))
```

for some fixed N, uniformly for 0<c<=b at sufficiently high k.
Here the shifted Gaussian identity in z is exact and the expectation
may be complex before taking its real part. Since

```text
||Lambda||²/2 = K²+||rho||²/2-(n-1)²/4,
```
the exponential error is o(exp(-cK)) uniformly as K→infinity:
R²/2-b²>0 and K sigma²<=b. Also a²/2=cK+O(x).
Uniformly for c in [0,b], sigma G tends to zero in probability,
x Lambda-cD tends to zero, and the truncation tends to the whole
space. The bounded reciprocal on the strip and continuity on a
neighborhood of the compact set {icD:0<=c<=b} give the uniform
limit of the expectation, J(icD)^(-1)=A_n(c). At c=0 use the
exact identity epsilon_k(n,0)=1. This proves the inner regime.

### Signed moments of the Fourier coefficients

Let m=(m_i) be a sum-zero integer weight, s(m)=sum |m_i|/2, and
Phi_x(m)=E exp(i sqrt(x) m.lambda). The normalized eigenspace
dimension is (H_k-H_(k-1))(H_k+H_(k-1)), H_k=binom(k+n-1,n-1).
The unnormalized numerator is

```text
sum_m 1_(s<=k) W_k(s) Phi_x(m),
W_k(s)=prod_(i=1)^d (k+i-s)/d!.
```
Use W_k without the support restriction to define a completed sum.

For the periodized density g_x, use coordinates sqrt(x)(lambda_i-lambda_n),
i<n, modulo 2pi and probability Haar measure. Its Fourier
coefficients are Phi_x(m) with m_n=-sum_(i<n)m_i. The unperiodized
density relative to Lebesgue measure is

```text
p_x(y)=x^(-(n²-1)/2) Delta(y,0)^2 exp[-Q(y)/x]
        / [sqrt(n) (2pi)^((n-1)/2) Z_n],
Q(y)=(sum y_i²-(sum y_i)^2/n)/2,  Z_n=prod_(j=1)^n j!.
```

This follows by integrating the common eigenvalue coordinate in
the variance-one GUE density. Haar periodization multiplies the
lattice sum by (2pi)^(n-1).

For each j=0,...,d, the signed Fourier moment

```text
M_j(x)=(-1)^j sum_m s(m)^j Phi_x(m)
```
is strictly positive for all sufficiently small x>0. For j=0 this
is simply the positive wrapped density at zero. To prove the other
claims, expand s^j=2^(-j)(sum_i |m_i|)^j. For a monomial supported on
a set J of r distinct indices, put p=n-r>=2 and choose n outside
J as reference by permutation symmetry. A factor |m_i| gives
the Fourier multiplier |D_i|. Evaluated at zero in coordinate i
its integral is the probability-Haar integral of the second
difference f(0)-(f(theta)+f(-theta))/2 divided by 1-cos theta.
A higher power |m_i|^l gives (-partial_i²)^floor(l/2) and an
additional |D_i| if l is odd. This integral and its products are
bounded on finitely many sup norms of derivatives of the slice,
by Taylor's theorem.

In the slice with unmarked coordinates set to zero, each lift
has pinned phase differences z_i=2pi l_i, including z_n=0.
Lift contributions where any two pinned coordinates coincide
vanish identically on the slice, and every derivative in marked
coordinates retains that vanishing. For distinct pinned integers
let mu be their phase mean. Write u_i=y_i-mu for the r free phases.
Completing the square gives exactly

```text
Q(y) = (sum_pinned (z_i-mu)^2)/2
     + (sum_marked u_i²-(sum_marked u_i)^2/n)/2.
```
The minimum pinned cost is

```text
E_p=pi² p(p²-1)/6,
```
attained exactly by consecutive pinned integer lifts. This follows
by writing the centered square norm as p^(-1) times the sum of all
squared pairwise differences. Sorting the p integers gives each
pairwise difference at least its index difference. The next cost
is separated by a positive gap since the costs belong to the
discrete lattice (2pi²/p) Z.

For each of the finitely many minimizing pinned tuples, multiply
the marked lift summand by a product of smooth cutoffs supported
on |u_i|<delta and equal to one on |u_i|<=delta/2, for any fixed
0<delta<pi/4. Periodize these localized summands in the marked
coordinates. At most one marked lift per coordinate contributes
in this support. The remainder, including the nonminimal pinned
tuples, and any fixed number of its derivatives in the marked
coordinates are O(x^(-N) exp[-(E_p+eta)/x]) for some eta>0.
Indeed the free quadratic form has smallest eigenvalue p/n
and hence a positive gap whenever a cutoff removes mass.
The pinned coordinates have the stated discrete gap. Factoring
out a strictly smaller gap leaves a summable fixed Gaussian
times a polynomial in the lift indices for x<=1. The underlying
difference-coordinate quadratic is coercive since the reference
coordinate is always zero. This also justifies all termwise
Fourier and derivative operations.

For a leading monomial with r=j distinct indices, each power is
one. Every localized summand vanishes as soon as a marked angle
is set to zero. When p is even, its phase mean is pi modulo 2pi
and the support misses zero. When p is odd, its phase mean is
zero modulo 2pi, and setting a marked angle to zero inside the
support forces its lift to be the middle pinned lift, killing
the Vandermonde. Consequently the product of the second-difference
operators on that local contribution has sign (-1)^j: all terms
with any marked angle set to zero vanish and, after integrating
the symmetrization over the symmetric torus, the remaining
term is exactly (-1)^j times

```text
int local density * prod_(i in J) (1-cos theta_i)^(-1) dHaar.
```
This integral is finite, since in the odd case each singular
factor has a canceled quadratic Vandermonde zero, and is strictly
positive. It is bounded from below by a fixed power of x times
a positive constant times exp(-E_p/x): restrict each u_i/sqrt(x)
to disjoint fixed positive intervals and use the explicit
Vandermonde and Gaussian formulas. Every other factor is bounded
there by constants or powers of x. Hence the exponentially
gapped remainder cannot change the sign.

For a monomial with r<j distinct indices the minimum pinned cost
is strictly larger because E_(n-r)>E_(n-j). The derivative
norm bound above shows these terms are exponentially smaller than
the leading distinct-index monomials. Their x-dependent factors
are at most polynomial. All distinct-index monomials have the
same sign (-1)^j by symmetry. Hence M_j(x)>0 for every
j=0,...,d at sufficiently small x.

### Leading coefficient from the two pinned modes

At the top degree j=d, p=2, the two minimizing pinned lifts have
difference z=±2pi and mean pi modulo 2pi. The product of the slice
denominators tends to 2^(-d). Integration of g_x on the d marked
coordinates gives the periodized density of the pinned difference
at zero, relative to probability Haar measure on one circle. Write

```text
W(x)=2pi sum_(l in Z) int_R^d p_x(y_1,...,y_d,2pi l) dy_1...dy_d.
```

Only the pinned lifts ±1 contribute at leading order. At fixed
z=±2pi, set y_i=z/2+sqrt(x) v_i. The Vandermonde product is

```text
z² prod_i (x v_i²-z²/4)^2 x^(d(d-1)/2) Delta(v)^2,
```
and the Jacobian gives x^(d/2). The resulting Gaussian integral is

```text
int Delta(v)^2 exp[-(sum v_i²-(sum v_i)^2/n)/2] dv
   = sqrt(n/2) (2pi)^(d/2) Z_d.
```
Only the common scalar direction changes variance, by n/2.
Dominated convergence after this substitution gives

```text
W(x) ~ 8 pi^(4d+5/2) / [(n-1)! n!] *
          x^(-(2n-5/2)) exp(-pi²/x).
```
The other lift terms and slice remainder have a strictly larger
exponential cost. Applying the same dominated convergence to
the product of the slice denominators gives the additional
factor 2^(-d) for each leading product of |D_i|. There are
binom(n,2) choices of the pinned pair and the expansion of s^d
gives d!/2^d for each distinct-index term. The leading coefficient
(-1)^d/d! of W_k(s) therefore makes the contribution of degree d
equivalent to

```text
binom(n,2) 4^(-d) W(x).
```

### Inclusion-exclusion at the finite cutoff

Write the cutoff correction as

```text
T_k(x) = sum_(s>k) W_k(s) sum_(m:s(m)=s) Phi_x(m).
```
The true character numerator is the completed polynomial sum minus
T_k(x), with the polynomial and restricted weights defined above. For fixed s>k, first assign the
strictly positive coordinates to a set P and the nonpositive coordinates
to its complement N. The group sums are then s and -s. For every
nonempty P and N, expand the sign restriction by multiplying
the factors 1 minus the indicator of the wrong sign in each coordinate.
A term of this expansion fixes a subset U of wrong-sign coordinates with
factor (-1)^|U|. The fixed entries u have u_i<=0 for i in P and u_i>0 for
i in N. The remaining entries in each group are unrestricted integers
whose sums are s-sum_(P intersect U) u_i and -s-sum_(N intersect U) u_i.
They have respective absolute sizes at least s. In each nonempty
term at least one free index is required in each group.

Write p,q for the free counts in P,N. The free-lattice sum has a coset
of the orthogonal direct sum of root lattices A_(p-1), A_(q-1) with
linear space V inside the real sum-zero space. Its perpendicular
component m0 consists of the fixed u and the group means on the
free coordinates. Thus

```text
||m0||²/2 >= ||u||²/2 + (1/p+1/q)s²/2,
||m0|| <= C_n(s+||u||).
```
This separates the Gaussian penalty of the wrong coordinates,
the group means, and the free lattice directions.

### Gaussian cancellation within a free group

Use Fourier transform convention exp(-2pi i <eta,v>) in V.
Poisson summation on the free lattice coset expresses its sum via
a Fourier sum over the dual root lattices, with bounded unit phases
from the coset and a fixed covolume factor. We need both a Gaussian
bound and an exact zero condition for this partial transform.

The full transform Phi_x on the Euclidean sum-zero space is
the characteristic function of the scaled, centered GUE eigenvalues,
whose density is proportional to Delta(y)^2 exp(-||y||²/(2x)).
The overall normalization is immaterial to the zero condition.
For fixed m0 in V-perp, partial Fourier inversion shows that the
transform in v of Phi_x(m0+v) vanishes whenever two coordinates
of 2pi eta within a free group coincide. Indeed it integrates
the squared Vandermonde Gaussian over y with V-projection 2pi eta
while adding only a plane-wave factor in V-perp.
In that affine plane every y has the same differences as 2pi eta
within each free group. A repeated coordinate in such a group
annihilates the squared Vandermonde identically. All inversions are
on Schwartz functions and the restriction formula follows by
Fourier inversion on V with the perpendicular coordinates integrated.

In the dual lattice, coordinates in a free group have integral
differences and zero sum. The nonzero contributions must therefore
use distinct integer-spaced coordinates in each free group of
size at least two. This costs ||2pi eta||²/2 >= pi² if either
group has size at least two. To see the inequality choose two
distinct coordinates from such a group, with absolute difference
at least 2pi, and use a²+b² >= (a-b)²/2.

The explicit polynomial Gaussian form of Phi_x gives the other
bound by Fourier transformation in V. Rescale the V-coordinate
by 1/sqrt(x). The resulting transform is a fixed polynomial in
sqrt(x) m0 and 2pi eta/sqrt(x) times the scalar

```text
x^(-dim(V)/2) exp(-x||m0||²/2 - ||2pi eta||²/(2x)).
```
The Gaussian-polynomial Fourier identity proves this expression,
including coefficients independent of x. Thus after summing over
the allowed dual lattice points and the wrong entries, the contribution
at shell s from terms with p+q>=3 is bounded in absolute value
by

```text
C_n x^(-N) (1+s)^N exp(-pi²/x - gamma x s²),  0<x<=1,
```
for some fixed N. For the dual-point sum keep the factor exp(-pi²/x)
and bound the leftover by a summable fixed Gaussian times a polynomial
in ||eta||. For the wrong-entry sum use the remaining
exp(-x||u||²/2) with polynomial moments, at a polynomial cost in 1/x.
There are only finitely many choices for the index sets.

At x=c/K, uniformly in compact positive c intervals, the weighted
sum over s>k of these terms is o(x^(-(2n-5/2)) exp(-pi²/x)),
the leading completed sum. Indeed
x s²>=x k²+2xk(s-k). The second term gives a uniform summable
geometric tail with its polynomial factors, and the first term
is of order K. Likewise, uniformly for x small and kx>=b'>0,
the bound is O(x^(-N') exp[-(pi²+gamma b'^2)/x]), because (1+k)^N exp(-gamma x k²) decreases in k on
k>=b'/x once x is small.

### The contribution from two large coordinates

Here exactly d entries are assigned wrong signs. Choose the two
free positions in n(n-1) ordered ways. For each u in Z^d, the
remaining sign assignment is unique: a wrong entry with u_i<=0
belongs to P, and a wrong entry with u_i>0 belongs to N.
Let u_plus and u_minus denote the respective sums of its positive
entries and magnitudes of its negative entries. The full vector is

```text
m(s,u)=(s+u_minus, -s-u_plus, u)
```
up to an index permutation. There is no free-lattice sum and the
inclusion-exclusion coefficient is (-1)^d. The part of T_k from
these terms is therefore exactly

```text
n(n-1) sum_(h>=1) binom(h-1,d) sum_(u in Z^d) Phi_x(m(k+h,u)).
```
Here the polynomial W_k(k+h)=(-1)^d binom(h-1,d) cancels the sign.
The first d summands vanish as dictated by the polynomial.

Put a=(n-1)/2. For fixed h and u and x=c/K,

```text
x||m(k+h,u)||²/2 = cK+c(2h-2a+||u||_1)+O(K^-1).
```
In the shifted squared Vandermonde polynomial, exactly 2n−3 edges
touch one of the two free positions. After scaling their squared
factors by K^(-1), they contribute (−c)^(2n−3) times 4 in total.
The extreme-to-extreme gap has ratio 2 in m/K, and the other
2n−4 edges have absolute ratio 1. The remaining edges connect
entries of u, whose shifts vanish. The Gaussian expectation of
their squared Vandermonde is Z_d. Since 2n−3 is odd, the precise limit is

```text
K^(−(2n−3)) exp(cK) Phi_(c/K)(m(k+h,u))
  -> -4 c^(2n−3) (Z_d/Z_n) exp[-c(2h-2a+||u||_1)].
```

This limit and the formula for the exponential are uniform on
compact positive c intervals for each fixed h,u. To sum the limits,
each of the 2n−3 large squared factors divided by K is bounded by
a fixed polynomial in 1+h+||u|| and the Gaussian coordinates.
The small-pair factors have the same kind of bound with no K
division. After integration, the polynomial majorant is multiplied
by exp[-a0(h+||u||_1)] for some a0>0 independent of K,c on a
given compact interval. In fact ||m||²/2>=s²+s||u||_1 and s/K
is eventually bounded below by 1/2. This justifies uniform
dominated convergence, including the polynomial binomial weight.

Since dim(V_k)~2 K^(2n−3)/[(n-1)!(n-2)!], the negative of this part of
T_k divided by dim(V_k) has equivalent

```text
2 c^(2n−3) exp((n-1)c) exp(-cK)
   * sum_(h>=1) binom(h-1,d) exp(-2ch)
   * sum_(u in Z^d) exp(-c||u||_1).
```
Set z=exp(-c). The first sum equals z^(2d+2)/(1-z²)^(d+1), and
the second equals [(1+z)/(1-z)]^d. The coefficient simplifies
to A_n(c). This term is positive at leading order.

For the uniform positivity at all x small with Kx>=b>pi, we also
need a direct bound when c is unbounded. In this part use only
||m||²/2>=s²+||u||²/2 from the two free groups. The original
Gaussian polynomial bound and wrong-entry sum give at most
C x^(-N)(1+s)^N exp(-x s²). Summing s>k then gives
O(x^(-N') exp[-b'^2/x]) for any pi<b'<b and all sufficiently
small x, by the previous monotonicity estimate with kx>=b'.
Both the one-coordinate-per-group part and the remaining parts
are therefore negligible relative to the positive completed
sum, uniformly in this region.

### Positivity at all noise strengths for sufficiently high rank

For x=c/K on compact positive c intervals, the completed sum has the
positive leading winding term derived above,
and the parts of the cutoff with a free group of size at least two
are negligible relative to that term. The remaining cutoff part
has the opposite sign and the exact strictly positive equivalent
A_n(c) exp(-cK) after subtraction. This proves the two-term formula,
including c=pi. It proves positivity at sufficiently large k on
any compact positive c interval since A_n and B_n are uniformly
strictly positive there.

For inner c in [0,b0], b0<pi, reuse the uniform contour argument
above. For c>=b1>pi with x sufficiently
small, the uniform tail bounds above apply. On x bounded
away from zero, reuse the uniform eventual high-rank theorem
from the pinned Library note. Select one compact interval to
bridge b0 to b1. This covers every real sigma for all sufficiently
large ranks at each fixed n.

## Worst-strength reconstruction cost at high rank

Fix $n\ge3$, set $K=k+(n-1)/2$, and write $E_k(c)=\varepsilon_k(n,\sqrt{c/K})$ for $c\ge0$. Put $A=A_n(\pi)$ and $B=B_n(\pi)$, with the prefactors from the two-term asymptotic above. For all sufficiently large `k`, there is a unique minimizing `c_k`. The two signed strengths $\pm\sqrt{c_k/K}$ attain the smallest multiplier, and
```text
c_k = π − (log K)/(4K) + log(A/B)/(2K) + o(1/K),
E_k(c_k) ~ 2 √(AB) K^(1/4) exp(−πK),
E_k(c_k+v/K)/E_k(c_k) → cosh(v).
```
The last convergence is locally uniform with derivatives of every fixed order in `v`. In particular $E_k''(c_k)\sim K^2 E_k(c_k)$. For bounded real `w`, changing to strength $\sigma=\sqrt{c_k/K}+w/K^{3/2}$ gives the local ratio $\cosh(2\sqrt\pi\,w)$. The reciprocal of the displayed minimum is the maximum inverse amplification of an ideally visible sector over all strengths.

### Localization of every global minimizer

At $c=\pi$, the two-term equivalent gives an exponentially small trial value. As $c\to\infty$ with `k` fixed the multiplier tends to $1/(H_k+H_{k-1})$, since every nonzero weight has a Fourier coefficient tending to zero and the zero-weight multiplicity is $H_k-H_{k-1}$. The limit has order $k^{1-n}$, exceeding the trial value for sufficiently large `k`. Continuity then gives attainment.

Write $u=K(c-\pi)+(\log K)/4$ and $D_K=K^{1/4}\exp(-\pi K)$. On bounded real `u`-intervals, expansion of $\pi^2/c$ gives
```text
E_k(c)/D_K → A exp(−u)+B exp(u)
```
uniformly. The trial point $u_*=\tfrac12\log(A/B)$ gives an upper bound $(2\sqrt{AB}+o(1))D_K$.

For any fixed $0<b<\pi<b_1$, the inner estimate on $c\le b$ gives $E_k(c)\ge C\exp(-bK)$. For $c\ge b_1$ and $x=c/K$ sufficiently small, the uniform outer estimate makes the total cutoff error at most half of the completed sum. The latter has the leading two-pinned-mode equivalent proved above. Dividing by the dimension gives
```text
E_k(c) ≥ C K^(−(2n−3)) x^(−(2n−5/2)) exp(−π²/x)
       ≥ C' K^(−(2n−3)) exp(−π²K/b_1).
```
For `x` bounded away from zero the uniform positive-noise lower bound is polynomial in $k^{-1}$. All three bounds exceed the trial value for large `k`, so every minimizer lies in $[b,b_1]$. As the endpoints can be arbitrarily close to $\pi$, every minimizer tends to $\pi$.

At any minimizer put $\delta=c-\pi$. Each positive term in the real two-term equivalent is at most a fixed multiple of `D_K`, since its own relative error tends uniformly to zero. Comparing the two terms separately gives
```text
Kδ ≥ −(log K)/4 − O(1),
K(π−π²/c) ≤ −(log K)/4 + O(1).
```
The second inequality gives $\delta<0$ for large `k`, so the first gives $K|\delta|=O(\log K)$. Therefore $K(\pi-\pi^2/c)=K\delta+o(1)$ and `u` is bounded. Uniform convergence on bounded intervals and strict minimization of $A e^{-u}+B e^u$ at `u_*` force every minimizing `u` to converge to `u_*`. This proves the location and value equivalents.

### Derivatives and uniqueness

The finite weight sum extends `E_k` to an entire function of `c`, since each coefficient is a polynomial in $x=c/K$ times `exp(−x||m||²/2)`. On a fixed complex disc in `u`, $c=\pi+[u-(\log K)/4]/K$ gives $\operatorname{Re}x\sim\pi/K$ and $x/\operatorname{Re}x\to1$ uniformly. The same two-term expansion holds there by the following estimates.

- The periodized density formula uses the principal power of `x` on the right half-plane. On compact subsets of that half-plane its lifts and their phase derivatives are normally convergent by `Re(1/x)>0`. Each Fourier coefficient agrees with its polynomial-Gaussian formula by holomorphic continuation from $x>0$. The localized slice formulas thus apply with the same cutoffs in the real phase variables. After factoring `exp(−E_p/x)`, each gapped remainder is bounded using `exp(−η Re(1/x))` and a fixed inverse power of `|x|`. For the leading pair substitute $y_i=z/2+\sqrt{\operatorname{Re}x}\,v_i$, with $z=\pm2\pi$. The free Gaussian has exponent `−(Re x/x) Q_free(v)`, where $Q_{\rm free}$ is the same positive quadratic form as in the real calculation. Its modulus is uniformly dominated by a fixed integrable Gaussian times the scaled Vandermonde polynomial bound. The marked angle denominators tend to 2 with a uniform bound on their reciprocals over the support. Dominated convergence gives the same coefficient after factoring `exp(−π²/x)` and the algebraic power of `x`, since the ratio $x/\operatorname{Re}x$ tends to one.
- The partial Poisson formulas and the exact coincidence zeros extend by holomorphic continuation. The absolute bound on each remaining Fourier term uses `exp(−Re(x)||m0||²/2 − Re(1/x)||2πη||²/2)` with the same polynomial bounds in `|x|`, `|x|^(-1)`, and the vector norms. The dual winding cost is at least $\pi^2$. The additional group-mean cost with $s>k$ gives exponential decay in `K` after the common winding term has been factored out. The geometric shell tail remains uniform because $k\operatorname{Re}x\to\pi$.
- For the two free coordinates the exact shifted Vandermonde formula is polynomial in `x` after Gaussian integration. Its large factors can also be estimated using the principal $\sqrt x$ in the shifted integral. After factoring `exp(−cK)`, the bound `||m(k+h,u_wrong)||²/2 ≥ (k+h)²+(k+h)||u_wrong||₁` gives the same polynomial times geometric majorant using $\operatorname{Re}c$ in a compact positive interval. Each summand converges uniformly to its limit at $c=\pi$. The absolute majorant permits summation and yields the prefactor `A`.

After division by `D_K`, the Gaussian exponents tend to $e^{-u}$ and $e^u$ with their stated prefactors, uniformly on every fixed complex `u`-disc. By Cauchy's integral formula all derivatives converge locally uniformly. The limiting second derivative $A e^{-u}+B e^u$ is positive on every bounded real interval. Choose one such interval containing `u_*` in its interior. Every global minimizer is in the interval for large `k`, and strict convexity there proves uniqueness. Evaluation at the minimizing `u` gives the curvature and translation by that `u` gives the normalized profile $\cosh(v)$. At the positive signed minimizer, changing strength by $w/K^{3/2}$ changes `c` by $(2\sqrt{c_k}\,w+O(K^{-1}))/K$, yielding the stated strength profile.

For three modes, consider the inverse amplification over strengths and ideally visible ranks $0\le k\le N$. If rank `N` is visible, it eventually attains the overall maximum. Indeed the successive minimum multipliers have ratio tending to $e^{-\pi}<1$, and the finitely many lower-rank minima are strictly positive by the three-mode theorem and their positive limits at large strength. For other fixed mode counts the same conclusion applies among ranks above the all-strength positivity cutoff.

## Reproducing the rational checks

Save the three Python blocks under their indicated filenames in one
directory with Python 3.12 and SymPy. The adjoint script checks the
two rational bounds in the uniform proof. The other two scripts
derive and check the exponential polynomials for the listed finite sectors.

```sh
python3 -B adjoint_uniform_certificate.py
python3 -B higher_rank_certificate.py 3 25
python3 -B higher_rank_certificate.py 4 10
python3 -B higher_rank_certificate.py 5 5
```

### `adjoint_uniform_certificate.py`

```python
"""Replay the two rational bounds in the uniform adjoint proof."""

from fractions import Fraction
from math import comb, factorial


def multiply(left, right):
    coefficients = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return coefficients


def main():
    cubic = [Fraction(1), Fraction(-1, 2), Fraction(1, 12), Fraction(-1, 144)]
    taylor = [Fraction((-1)**j, 2**j * factorial(j)) for j in range(7)]
    power = [Fraction(1)] + [Fraction(0)] * 8
    for i, coefficient in enumerate(multiply([2, 0, Fraction(1, 4)], taylor)):
        power[i] -= coefficient
    for i, coefficient in enumerate(multiply(cubic, cubic)):
        power[i] += 4 * coefficient

    bernstein = [
        sum(power[j] * 3**j * Fraction(comb(i, j), comb(8, j)) for j in range(i + 1))
        for i in range(9)
    ]
    assert min(bernstein) == Fraction(2049, 40960) > Fraction(1, 20)

    exponential_lower = sum(Fraction(3, 2)**j / factorial(j) for j in range(7))
    assert exponential_lower == Fraction(4585, 1024)
    tail_margin = 1 - Fraction(17, 4) / exponential_lower
    assert tail_margin == Fraction(233, 4585) > Fraction(1, 20)
    print("Uniform adjoint bound verified.")


if __name__ == "__main__":
    main()
```

### `spectrum.py`

```python
"""Exact Fourier coefficients for variance-one GUE eigenvalues."""
from collections import defaultdict
from functools import cache
from itertools import permutations, product
from math import comb, factorial
import sys

import sympy as sp

t = sp.Symbol("t")
x = sp.Symbol("x", nonnegative=True)


def gaussian_moment(n):
    if n % 2:
        return 0
    return factorial(n) // (2 ** (n // 2) * factorial(n // 2))


@cache
def vandermonde_terms(modes):
    coords = sp.symbols(f"z:{modes}")
    return sp.Poly(
        sp.prod((coords[i] - coords[j]) ** 2
                for i in range(modes) for j in range(i)),
        *coords,
    ).terms()


@cache
def shifted_moment(degree, weight):
    return sp.Poly(sum(
        comb(degree, j) * gaussian_moment(degree - j) * (sp.I * weight * t) ** j
        for j in range(degree + 1)
    ), t)


@cache
def fourier_polynomial(weight):
    modes = len(weight)
    polynomial = sp.Poly(0, t)
    for powers, coefficient in vandermonde_terms(modes):
        term = sp.Poly(coefficient, t)
        for degree, entry in zip(powers, weight):
            term *= shifted_moment(degree, entry)
        polynomial += term
    normalization = factorial(modes) * sp.prod(factorial(j) for j in range(modes))
    assert all(j % 2 == 0 for (j,), _ in polynomial.terms())
    return sum(coefficient * x ** (j // 2)
               for (j,), coefficient in polynomial.terms()) / normalization


def spectrum(modes, rank):
    polynomials = defaultdict(lambda: 0)
    for prefix in product(range(-rank, rank + 1), repeat=modes - 1):
        weight = prefix + (-sum(prefix),)
        if weight != tuple(sorted(weight)):
            continue
        positive_sum = sum(max(0, v) for v in weight)
        if positive_sum > rank:
            continue
        multiplicity = comb(rank - positive_sum + modes - 2, modes - 2)
        frequency = sum(v * v for v in weight) // 2
        polynomials[frequency] += (
            multiplicity * len(set(permutations(weight))) * fourier_polynomial(weight)
        )
    return {a: sp.expand(poly) for a, poly in sorted(polynomials.items())}


if __name__ == "__main__":
    modes, max_rank = map(int, sys.argv[1:])
    for rank in range(1, max_rank + 1):
        polynomials = spectrum(modes, rank)
        print(modes, rank, polynomials, flush=True)
```

### `higher_rank_certificate.py`

```python
"""Rational positivity certificates for finite higher-rank GUE spectra."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
import sys

import sympy as sp

from spectrum import spectrum, x

TAYLOR_DEGREE = 14
DYADIC_SCALE = 2**164


def floor_scaled(value):
    return (value.numerator * DYADIC_SCALE) // value.denominator


def ceil_scaled(value):
    return -floor_scaled(-value)


@cache
def exponential_interval(endpoint):
    """Enclose exp(-endpoint), for 0 <= endpoint < 100."""
    total = Q(1)
    term = Q(1)
    for j in range(1, 100):
        term *= endpoint / j
        total += term
    remainder = term * endpoint / 100 / (1 - endpoint / 101)
    return Q(floor_scaled(1 / (total + remainder)), DYADIC_SCALE), Q(
        ceil_scaled(1 / total), DYADIC_SCALE
    )


def coefficient_lists(modes, rank):
    polynomials = spectrum(modes, rank)
    return {
        rate: [Q(coef) for coef in reversed(sp.Poly(polynomial, x).all_coeffs())]
        for rate, polynomial in polynomials.items()
    }


def shift_scale(coefficients, lower, length):
    return [
        sum(coefficients[j] * comb(j, i) * lower**(j-i)
            for j in range(i, len(coefficients))) * length**i
        for i in range(len(coefficients))
    ]


def bernstein_min(coefficients):
    degree = len(coefficients)-1
    return min(
        sum(coefficients[j] * Q(comb(i,j), comb(degree,j)) for j in range(i+1))
        for i in range(degree+1)
    )


def prove_interval(polynomials, left, right, depth=0):
    lbase, ubase = exponential_interval(left)
    width = right - left
    approximation = [Q(0)] * (max(map(len, polynomials.values()))+TAYLOR_DEGREE)
    error = Q(0)
    for rate, polynomial in polynomials.items():
        lo = Q(floor_scaled(lbase**rate), DYADIC_SCALE)
        hi = Q(ceil_scaled(ubase**rate), DYADIC_SCALE)
        shifted = shift_scale(polynomial, left, width)
        factor = rate * width
        exp_poly = [(-factor)**j/Q(factorial(j)) for j in range(TAYLOR_DEGREE+1)]
        error += sum(map(abs, shifted)) * (
            hi-lo + lo*factor**(TAYLOR_DEGREE+1)/factorial(TAYLOR_DEGREE+1)
        )
        for i, a in enumerate(shifted):
            for j, b in enumerate(exp_poly):
                approximation[i+j] += lo*a*b
    approximation[0] -= error
    if bernstein_min(approximation) > 0:
        return 1
    assert depth < 16, (left, right)
    mid = (left + right)/2
    return (
        prove_interval(polynomials, left, mid, depth+1)
        + prove_interval(polynomials, mid, right, depth+1)
    )


def prove(modes, rank):
    coefficients = coefficient_lists(modes, rank)
    for cutoff in (12, 20, 28, 40, 60):
        if any(cutoff * rate < len(polynomial)-1
               for rate, polynomial in coefficients.items() if rate):
            continue
        _, upper = exponential_interval(Q(cutoff))
        tail = sum(
            sum(abs(coef) * cutoff ** j for j, coef in enumerate(polynomial)) * upper**rate
            for rate, polynomial in coefficients.items() if rate
        )
        if tail < coefficients[0][0]:
            break
    else:
        raise AssertionError("No verified tail bound")
    count = prove_interval(coefficients, Q(0), Q(cutoff))
    print(modes, rank, count, "verified intervals", flush=True)


if __name__ == "__main__":
    modes, max_rank = map(int, sys.argv[1:])
    for rank in range(2, max_rank+1):
        prove(modes, rank)
```
