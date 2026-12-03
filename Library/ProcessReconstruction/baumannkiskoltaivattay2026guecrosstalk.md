---
bibkey: baumannkiskoltaivattay2026guecrosstalk
authors: Attila Baumann, Zsolt Kis, János Koltai, and Gábor Vattay
year: 2026
title: "Multiphoton classical shadow tomography in noisy linear-optical networks: Adjoint-tower inversion and coherent crosstalk"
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

The adjoint sector k=1 has ε₁(M,σ)>0 for every M ≥ 2 and every real σ.
For k ≥ 2, exact certificates cover M=3 through k=25, M=4 through k=10,
and M=5 through k=5. The unrestricted higher-sector question remains
open. The new positivity bounds use Okuyama's finite-dimensional GUE
spectral form factor and Baumann et al.'s character formula.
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

### M ≥ 20

Use the split x=3/M and write h=1/M. For 0≤y=Mx≤3, the degree-three alternating lower bound for S_M(x)/M is

```
1 − (1−h)y/2 + (1−h)(1−2h)y²/12 − (1−h)(1−2h)(1−3h)y³/144.
```

The ratio of successive absolute series terms after degree three is bounded by 3/[(r+1)(r+2)], from degree r to degree r+1. After division by 1−h, the derivative of the cubic is
−1/2+(1−2h)y/6−(1−2h)(1−3h)y²/48, which is nonpositive for 0≤y≤3. At y=3 it is ≥1/16 for 0≤h≤1/20, verified by the rational Bernstein calculation below. Therefore e^(−x) S_M² ≥ (1−3/M) M²/256 >1 below the split.

For the connected term at the split, truncate L_j(x) at degree six to P_j(x)=Σ_(r=0)^6 (−1)^r (j)_r x^r/(r!)², using the falling factorial. For j<M and 0≤x≤3/M, the uniform error is at most δ=3^7/(7!)² by the alternating-series estimate. The diagonal harmonic oscillator representation A(i√x) in Okuyama's Appendix A gives |L_j(x)|≤e^(x/2). Thus |P_j|≤e^(3/40)+δ<2 and L_j²≥P_j²−4δ. In particular

```
C_M(3/M) ≥ ∫_0^3 (1−hy) [h Σ_j P_j(hy)² − 4δ] dy.
```

For each pair r,s the exact factor from summing their falling factorials is

```
h^(r+s+1) Σ_(j=0)^(M−1) (j)_r (j)_s
 = Σ_(l=0)^min(r,s) binom(r,l)binom(s,l) l! h^l
     × ∏_(i=0)^(r+s−l) (1−i h)/(r+s−l+1).
```

This uses the overlap decomposition of two injections followed by the sum of a falling factorial. Integration gives a degree at most 13 rational polynomial in h. Its Bernstein coefficients on [0,1/20], after subtracting 1, are all greater than 1/20. This proves C_M(3/M)>1 and controls the entire region above the split.

### 3 ≤ M ≤ 19

For F_M=Σ_(j<M) L_j² and Q_M=Σ_(r=0)^deg(F_M) F_M^(r), one has Q_M−Q_M′=F_M. By Laguerre orthogonality ∫_0^∞ e^(−x)F_M=M, so C_M=M−e^(−x)Q_M. The degree-12 Taylor polynomial E_12(x) is a lower bound for e^x on x≥0. The exact certificate checks both

```
(M−1)E_12(3/M)−Q_M(3/M)>0,
(M−1)E_12(x)−Q_M(x)+S_M(x)²>0    on [0,3/M].
```

The second follows from positive Bernstein coefficients on that whole interval for each M. The first and monotonicity of C_M handle the tail. The known two-mode result is Baumann et al. Proposition 6. For clarity, the three-mode numerator is 2+e^(−x)(6−18x+9x²−2x³). In particular ε_1(3;1)=(2−5/e)/8>0. A change of variance merely rescales σ and leaves all-strength positivity invariant. [Open problem after Proposition 6](https://arxiv.org/html/2612.03989v1)

## Exact certificates for additional finite ranks

The character in Proposition 6 is |h_k(e^(iσλ))|²−|h_(k−1)(e^(iσλ))|². A weight m∈Z^M of sum zero and positive mass s=Σ_i max(m_i,0) occurs in this difference with multiplicity binom(k−s+M−2,M−2) when s≤k. This counts common occupations in the two complete homogeneous monomials, followed by subtracting the k−1 count. For independent N(0,1) random variables X_i the Gaussian shift formula yields

```
E_GUE exp(iσ m·λ) =
    e^(−x ||m||²/2) E[Δ(X+iσm)²]/(M! ∏_(j=0)^(M−1) j!).
```

The denominator is E[Δ(X)²] by the monic Hermite norms. The shifted expectation is a polynomial in x whose coefficients follow from the elementary Gaussian moments. Enumerating the weights up to permutation gives the exact real exponential polynomial for dim(V_k) ε_k. Its rate-zero coefficient is positive.

On every finite interval [a,b], write x=a+(b−a)u and 0≤u≤1. Enclose e^(−a) by rational bounds from the positive Taylor series for e^a and a geometric bound on its remainder, then round outwards to dyadics and raise to each integer rate. For rate d, multiply the lower endpoint enclosure by the degree-14 Taylor polynomial for exp(−d(b−a)u). The uniform error is bounded by the enclosure width plus the lower enclosure times [d(b−a)]^15/15!. Multiplying by the absolute coefficient sum of the shifted polynomial and summing yields a certified common error. Subtract it from the constant coefficient of the polynomial approximation. Positive Bernstein coefficients certify the interval. The terminal tail uses the monotonicity of each x^j exp(−d x) beyond x≥j/d and compares the sum of the absolute estimates to the rate-zero coefficient. This proof works directly with the actual observation eigenvalues.

## Reproducing the rational checks

Save the three Python blocks under their indicated filenames in one
directory with Python 3.12 and SymPy. The adjoint script checks the
polynomial bounds appearing in the all-mode proof. The other two scripts
derive and check the exponential polynomials for the listed finite sectors.

```sh
python3 -B adjoint_certificate.py
python3 -B higher_rank_certificate.py 3 25
python3 -B higher_rank_certificate.py 4 10
python3 -B higher_rank_certificate.py 5 5
```

### `adjoint_certificate.py`

```python
"""Exact rational checks for rank-one GUE crosstalk positivity."""
from math import comb, factorial

import sympy as sp

x, h = sp.symbols("x h")


def bernstein_coefficients(poly, variable, left, right):
    shifted = sp.Poly(sp.Poly(poly, variable).as_expr().subs(
        variable, left + (right - left) * variable
    ), variable)
    degree = shifted.degree()
    power = list(reversed(shifted.all_coeffs()))
    return [sum(power[j] * sp.Rational(comb(i, j), comb(degree, j))
                for j in range(i + 1)) for i in range(degree + 1)]


def certificate(poly, variable, left, right, depth=0):
    if min(bernstein_coefficients(poly, variable, left, right)) > 0:
        return 1
    assert depth < 12, (left, right)
    mid = (left + right) / 2
    return (certificate(poly, variable, left, mid, depth + 1)
            + certificate(poly, variable, mid, right, depth + 1))


def averaged_power(r, s):
    return sum(
        sp.Rational(comb(r, l) * comb(s, l) * factorial(l), r+s-l+1)
        * h**l * sp.prod(1-j*h for j in range(r+s-l+1))
        for l in range(min(r, s)+1)
    )


def large_dimensions():
    remainder = sp.Rational(3**7, factorial(7)**2)
    integral = -4 * remainder * (3 - sp.Rational(9, 2)*h)
    for r in range(7):
        for s in range(7):
            degree = r+s
            factor = sp.Rational((-1)**degree, factorial(r)**2 * factorial(s)**2)
            moment = sp.Rational(3**(degree+1), degree+1) - h*sp.Rational(
                3**(degree+2), degree+2
            )
            integral += factor * moment * averaged_power(r, s)
    poly = sp.expand(integral - 1)
    result = min(bernstein_coefficients(poly, h, 0, sp.Rational(1, 20)))
    assert result > sp.Rational(1, 20)
    print("N>=20 connected bound excess >", sp.Rational(1, 20), flush=True)

    third_degree_at_three = (1-sp.Rational(3, 2)*(1-h)
        + sp.Rational(3, 4)*(1-h)*(1-2*h)
        - sp.Rational(3, 16)*(1-h)*(1-2*h)*(1-3*h))
    assert min(bernstein_coefficients(
        sp.expand(third_degree_at_three-sp.Rational(1, 16)), h, 0, sp.Rational(1, 20)
    )) >= 0


def small_dimensions():
    exponential_lower = sum(x**j / factorial(j) for j in range(13))
    for n in range(3, 20):
        f = sp.Poly(sum(sp.laguerre(j, x)**2 for j in range(n)), x)
        q = sum(f.diff((0, j)).as_expr() for j in range(f.degree()+1))
        assert q.subs(x, 0) == n
        s = sp.assoc_laguerre(n-1, 1, x)
        cut = sp.Rational(3, n)
        tail_test = (n-1)*exponential_lower - q
        assert tail_test.subs(x, cut) > 0, n
        count = certificate(sp.expand(tail_test+s**2), x, sp.Rational(0), cut)
        print(n, "certified", count, "intervals", flush=True)


if __name__ == "__main__":
    large_dimensions()
    small_dimensions()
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
