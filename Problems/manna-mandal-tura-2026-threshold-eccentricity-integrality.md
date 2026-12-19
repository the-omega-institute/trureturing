---
slug: manna-mandal-tura-2026-threshold-eccentricity-integrality
bibkey: mannamandaltura2026thresholdmasteridentity
doi: null
url: https://arxiv.org/html/2610.22838v1#S13.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_diophantine
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.infinite_family
---

# Four-run threshold graph eccentricity integrality

## Problem

Pallabi Manna, Santanu Mandal and Fernando C. Tura, *The Spectral Theory of
Threshold Graphs: A Survey*, arXiv:2610.22838v1, §13.2, printed p. 17,
state Conjecture 13.6.

> For m=2 connected threshold graphs, ε-integrality (equivalently,
> integrality of the 3×3 quotient matrix on blocks S₁,T₁,S₂
> remaining after Theorem 13.5’s reduction) is governed by a single
> cubic Diophantine condition on (s₁,t₁,s₂), satisfied by infinitely
> many triples — e.g. computationally, (s₁,t₁,s₂)=(7,5,6) is a
> verified solution, with t₂≥1 arbitrary.

[Library note](../Library/QuadraticForms/mannamandaltura2026thresholdmasteridentity.md) · [Issue #45695](https://github.com/the-omega-institute/trureturing/issues/45695)

## Statement correspondence

| Source clause | Lean counterpart |
| --- | --- |
| Four positive creation runs | `graph a b c t` on run-labelled vertices, with all four sizes positive |
| Source convention | `eccentricityMatrix false`, which retains distance at the maximum of the two endpoint eccentricities |
| Connected graph and quotient correspondence | `spectrum_factor` gives connectedness, the half-quotient characteristic polynomial and the entire graph characteristic polynomial |
| Cubic criterion | `integral_iff_cubic` and `integral_iff_diophantine` |
| Singleton first run | `integral_iff_singleton` |
| Infinitely many positive triples | `infinite_family`, with first run at least the family index |
| Printed triple | `not_printedTripleClaim` excludes even one integral graph with the indicated triple and positive final run |

## Resolution

Every final vertex is universal and has eccentricity one. Every earlier
vertex has eccentricity two, including singleton runs, because it has a
nonneighbor in the first or third independent run. All final-to-earlier
entries in the maximum-rule eccentricity matrix vanish.

The run-constant matrix on the earlier runs is twice the matrix with
rows (a−1,0,c), (0,0,c), (a,b,c−1). Its half-eigenvalue polynomial is

$$p(y)=y(y-(a-1))(y-(c-1))-cay-cb(y-(a-1)).$$

The characteristic polynomial also has local factors at −2, 0, −2
with multiplicities a−1, b−1, c−1, and at −1 and t−1 with multiplicities
t−1 and one. A rational root of the integer monic cubic is an integer.
Consequently integrality of the graph is equivalent to the cubic
splitting into three integer roots, counted with multiplicity.

Equivalently there are integers r,s,u satisfying

$$
r+s+u=a+c-2,\quad
rs+ru+su=(a-1)(c-1)-c(a+b),\quad
rsu=-bc(a-1).
$$

For a≥2 the three roots are signed divisors of the nonzero integer
bc(a−1), giving a finite search. For a=1 the equivalent test is that
(c−1)²+4c(1+b) is a square. Its square root has the required parity.

The printed example has cubic y³−11y²−42y+180. Modulo eleven the
polynomial y³+2y+4 has no root, so the example fails for every positive
final run. The general existence assertion holds. For every k≥2,
(a,b,c)=(2k²−1,k²(4k²−1),1) yields roots −a−1,a−k,a+k and is integral for
all t≥1. The first run grows without bound.

## Literature

The primary v1 text supplies the maximum-endpoint rule and the
final-clique decomposition in Theorem 13.5. The complete three-run
criterion, example obstruction and infinite family above settle
Conjecture 13.6 with a correction to its printed example.
The cograph survey arXiv:2611.06981v1 contains a related block identity.
ArXiv:2612.02794v1 concerns ordinary distance-matrix inertia.
Related metadata include Qiu–Tang (DOI 10.1016/j.dam.2021.12.024)
and Andelić et al. (DOI 10.1007/s12190-022-01758-3).

## ASSUMED-UNVERIFIED

Completeness of the wider literature screen is unverified. The full
text of Qiu–Tang was unavailable in the screen accompanying issue #45695.
