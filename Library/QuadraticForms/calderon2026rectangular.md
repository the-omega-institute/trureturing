---
bibkey: calderon2026rectangular
authors: Kevin Calderon
year: 2026
title: "Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients"
doi: 10.48550/arXiv.2608.00347
url: https://arxiv.org/abs/2608.00347v1
claim: "Conjecture 6.3 asks for reciprocal first and second moment congruences for inert primes in imaginary quadratic orders. Conjecture 6.4 asks for the adjacent rectangular-ratio congruence and p-adic convergence in the same setting."
strata_touched:
  - D5/S3/Arith/Congruence/QuadraticOrderMoments/CalderonReciprocalMoments
  - D5/S3/Arith/Congruence/QuadraticRectangles/CalderonRectangularCongruence
license: citation-only
triage: anchor
---

# Reciprocal moments and rectangular ratios in imaginary quadratic orders

## Verified locator

DOI: 10.48550/arXiv.2608.00347. Source: https://arxiv.org/abs/2608.00347v1.
Conjecture 6.3 is on PDF page 19. Equations (6.1) and (6.3) specify its setting.

Conjecture 6.4 is in §6.1 on PDF page 20. Equations (6.1), (6.2) and
(6.3) give the basis, rectangular coefficient and inert-prime conditions.
The same section sketches the translated-block reduction.
[arXiv v1, §6.1](https://arxiv.org/html/2608.00347v1#S6.SS1)

## Source statement

“Let ω satisfy (6.1), and let p satisfy (6.3). Then, for every k ≥ 1,
H₁,ω(k) ∈ p²ᵏOω,p, H₂,ω(k) ∈ pᵏOω,p.”

The source TeX states:

> Let $\omega$ satisfy \eqref{eq:omega-minimal-polynomial}, and let $p$ satisfy
> \eqref{eq:omega-inert-prime}.  Then, for every $k\geq1$,

$$
H_{1,\omega}(k)\in p^{2k}\mathcal O_{\omega,p},
\qquad
H_{2,\omega}(k)\in p^k\mathcal O_{\omega,p}.
$$

The setting is ω² − Tω + N = 0, T,N ∈ ℤ, Δ = T² − 4N < 0,
p > 5, p ∤ Δ, and (Δ/p) = −1. The source defines

$$
U_{\omega,k}:=\{x+y\omega:1\leq x,y\leq p^k,\quad p\nmid(x,y)\},
\qquad H_{r,\omega}(k):=\sum_{z\in U_{\omega,k}}z^{-r}.
$$

Here p ∤ (x,y) means that the two coordinates are not simultaneously divisible
by p. The local order is Oω,p = ℤp[ω]. Both coordinates use positive
representatives, including pᵏ for the zero residue.

## Scope

The paper states Conjecture 6.3 as a conjecture. The Lean result proves both
congruences for all its admissible parameters, using the literal adjoin-root
ring over the p-adic integers. Conjecture 6.4, the ω-Ljunggren analogue, uses
the hypotheses of Conjecture 6.3, with k ≥ 1, A ≥ C ≥ 1 and B ≥ D ≥ 1.
Its preceding derivation assumes the two bounds H₁,ω(k) ∈ p²ᵏOω,p and
H₂,ω(k) ∈ pᵏOω,p; this result discharges that reciprocal-moment premise.
Conjecture 6.5, the ω-Bailey analogue, instead states the inert-prime
condition (6.3) and the digit ranges 1 ≤ γ ≤ α ≤ p − 1 and
1 ≤ δ ≤ β ≤ p − 1. The source precedes it with Frobenius strip
factorizations and states no Conjecture 6.3 reciprocal-moment premise for
it, so this result discharges no such premise for Conjecture 6.5.
Sharpness of the moment bounds and the one-digit congruence of Conjecture 6.5
are outside the scope of these results.

## Conjecture 6.4

The coefficient in (6.2) divides the product of the upper-corner factors
$(A-i)+(B-j)\omega$ for $0\le i<C$ and $0\le j<D$ by the product of
$x+y\omega$ for $1\le x\le C$ and $1\le y\le D$. Under the same
inert-prime hypotheses and with $A\ge C\ge1$ and $B\ge D\ge1$, write
$R_k$ for the ratio with all four dimensions scaled by $p^k$. The conjecture
asserts $R_k-R_{k-1}\in p^{3k}\mathcal O_{\omega,p}$ for $k\ge1$
and convergence of $(R_k)_{k\ge0}$ in $\mathcal O_{\omega,p}$.

The Stage A theorem `CalderonRectangles.conjecture64` uses the literal
source ratio and a root-preserving embedding into the inert quadratic
field. It supplies integral lifts from scale zero, proves the adjacent
congruence using both frozen reciprocal moment bounds on each translated
unit block, and obtains convergence in the p-adic coordinate topology.
[Settlement for #37194](https://github.com/the-omega-institute/trureturing/issues/37194#issuecomment-7302372154)

## Definition fidelity

| Source expression (page 19) | Lean expression |
| --- | --- |
| $\mathcal O_{\omega,p}:=\mathbb Z_p[\omega]$ | `R`: adjoin-root of $X^2-TX+N$ over `PadicInt p` |
| $x+y\omega$ | `element`: natural casts and the pinned `AdjoinRoot.root` |
| $U_{\omega,k}:=\{x+y\omega:1\le x,y\le p^k,\ p\nmid(x,y)\}$ | `U`: the finite image of the filtered positive rectangle in `R` |
| $H_{r,\omega}(k):=\sum_{z\in U_{\omega,k}}z^{-r}$ | `H1`, `H2`: sums over that finite set using `Ring.inverse`, the underlying inverse unit value |

In the admissible setting every element of `U` is a unit. Mathlib's
`Ring.inverse` equals the underlying value of that unit's inverse; its
zero value on nonunits does not occur in the conjecture. The internal shifted
coordinate subtype is related bijectively to the literal finite set inside
the proof of `result`, so the sums count each ring element once.
