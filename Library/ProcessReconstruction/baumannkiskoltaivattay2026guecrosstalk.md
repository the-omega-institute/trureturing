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
