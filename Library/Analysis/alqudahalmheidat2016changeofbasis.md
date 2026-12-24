---
bibkey: alqudahalmheidat2016changeofbasis
authors: Mohammad A. AlQudah and Maalee N. AlMheidat
year: 2016
title: "Change of basis for generalized Chebyshev Koornwinder's type polynomials of first kind"
doi: 10.48550/arXiv.1503.07393
url: https://arxiv.org/abs/1503.07393v3
claim: "Theorem 1.1 with M = N = 0 expands the Chebyshev polynomial of degree r on [0,1] in the degree-r Bernstein basis with coefficients proportional to (-1)^(r-i) C(2r,2i)/C(r,i), and Eq. (1.6) gives the ratio (2r-2i+1)/(2i-1) of consecutive moduli. The printed coefficients are too small by the factor C(2r,r)/2^(2r)."
strata_touched:
  - D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients
license: citation-only
triage: anchor
---

# Bernstein coefficients of Chebyshev polynomials of the first kind

Theorem 1.1 expands a family with parameters $M,N\ge0$ in the Bernstein basis
$B^r_i(x)=\binom ri x^i(1-x)^{r-i}$ on $[0,1]$. The paper quotes the theorem from AlQudah,
International Journal of Applied Mathematical Research 4(4) (2015), 519–524, which was not opened.

For $M=N=0$ all the numbers $\lambda_k$ of Eq. (1.4) vanish, and Eq. (1.3) defines the polynomial of
the family as $\frac{(2r-1)!!}{(2r)!!}T_r$. Equation (1.5) then prints it as
$\frac{(2r-1)!!}{(2r)!!}\sum_i(-1)^{r-i}\eta_{i,r}B^r_i$ with
$\eta_{i,r}=\binom{2r}{r}\binom{2r}{2i}\big/\big(2^{2r}\binom ri\big)$.

The number $\eta_{i,r}$ already contains the factor $\binom{2r}{r}/2^{2r}$, which equals
$\frac{(2r-1)!!}{(2r)!!}$. The printed formula is therefore too small by that factor. For $r=1$ it gives the
coefficients $-\frac12,\frac12$ of $T_1$ instead of $-1,1$. After removing the repeated factor the
coefficients of $T_r$ are $(-1)^{r-i}\binom{2r}{2i}/\binom ri$. The signs are correct as printed, and
so is Eq. (1.6), the recurrence $\eta_{i,r}=\frac{2r-2i+1}{2i-1}\eta_{i-1,r}$.

The argument is written $x$ in Theorem 1.1. Version 2 of the same arXiv record states the
expansion for $T_n(2x-1)$ in Eq. (1.9), with the constant sign $(-1)^{n+1}$ where the alternating sign
$(-1)^{n-k}$ is needed. For $n=1$ the printed sign would give the constant $1$ instead of $2x-1$.

Both versions refer to A. Rababah, *Transformation of Chebyshev–Bernstein polynomial basis*,
Computational Methods in Applied Mathematics 3 (2003), 608–622, DOI 10.2478/cmam-2003-0038,
for the classical case. That article was not opened.

## Locator

Version 3, Theorem 1.1, Eqs. (1.5) and (1.6), p. 3. Version 2, Eq. (1.9), p. 3.
[DOI](https://doi.org/10.48550/arXiv.1503.07393) · [Version 3](https://arxiv.org/abs/1503.07393v3) · [Version 2](https://arxiv.org/abs/1503.07393v2)
