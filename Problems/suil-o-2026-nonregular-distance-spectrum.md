---
slug: suil-o-2026-nonregular-distance-spectrum
bibkey: osuil2026threedistanceeigenvalues
doi: 10.48550/arXiv.2611.00126
url: https://arxiv.org/abs/2611.00126v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result
---

# Suil O’s proposed classification of non-transmission-regular distance spectra is refuted

## Problem

Suil O asks in Section 4, “We ask whether $G_{36}$ and $G_{55}$ are the only connected graphs with exactly three distinct distance eigenvalues, the middle one being $0$, that are not transmission-regular.” The question ranges over finite connected simple graphs of arbitrary diameter. [Section 4, p. 10](https://arxiv.org/pdf/2611.00126v1#page=10) · [Preregistration #38077](https://github.com/the-omega-institute/trureturing/issues/38077)

| Source clause | Formal counterpart |
| --- | --- |
| Finite connected simple graph | A type $V$ with `Fintype` and `DecidableEq`, and `G : SimpleGraph V` with `G.Connected`. |
| Distance spectrum with three distinct values and middle value zero | The real matrix of shortest-path distances has spectrum $\{0,a,b\}$ for $a<0<b$. |
| Failure of transmission regularity | Two vertices have unequal row sums of the same distance matrix. |
| Isomorphic to one of the named graphs | A graph isomorphism to the switch of a column in the $6\times6$ lattice graph or to the switch of the pairs through one point in the triangular graph $T(11)$. |

[Library note](../Library/GraphInvariants/osuil2026threedistanceeigenvalues.md)

## Motivation

Theorem 1.3 exhibits two exceptional graphs and classifies a restricted switching construction. Section 4 asks whether the same two graphs exhaust the class when those construction hypotheses are dropped. [Theorem 1.3 and Section 4](https://arxiv.org/pdf/2611.00126v1#page=3)

## Gap

The tier-one preregistration records the versioned article, related work on three distance eigenvalues, and targeted searches for an answer or the same construction. No settlement was identified within that search scope. [Preregistration #38077](https://github.com/the-omega-institute/trureturing/issues/38077) · [Koolen–Hayat–Iqbal](https://doi.org/10.1016/j.laa.2016.04.036) · [Zhang–Lin](https://doi.org/10.1016/j.amc.2023.127848)

## Route

Use the binary cube on the coordinates of $\mathbb F_{256}$. Its even zero-sum code has minimum Hamming distance at least four. Write $d=256$, $L=d(d-1)$, $a=2^{44}$, $b=255$, and $z=2^{160}-65\cdot2^{122}+5d$. Set
$$
n=(da^2+b^2)z,\qquad T=(d+1)abz,\qquad u=(d+1)b^2z.
$$
Let $X=(2^d-n)/L$, $Y=(T/(d-1)-16X)/4$, and $Z=(-u-128Y)/16$. Delete $(Z-Y)/2$, $X-Z$, and $(Z+Y)/2$ free affine orbits at weights 122, 120, and 118, respectively.

For even weight $w$, character averaging gives
$$
d\,|\mathrm{CodeLayer}(w)|
=\binom{256}{w}+255(-1)^{w/2}\binom{128}{w/2}.
$$
A nonidentity affine map has at most one fixed coordinate and at most 128 cycles, so at most $(L-1)2^{128}$ words in the layer can be fixed by such a map. The exact layer inequalities leave enough free orbits for each deletion.

At Hamming distance at least two from a target, the moves toward it are pairwise at distance two. At most one of them lies in the deleted code. Iterating a surviving move gives a shortest path of Hamming length. The survivor sign matrix $H$ satisfies $H^\mathsf{T}\mathbf1=-T\mathbf1$ and $H^\mathsf{T}H=(n-u)I+uJ$ by affine two-transitivity and the selected counts. Since $2D=dJ-HH^\mathsf{T}$, the identity $dT^2=((d+1)n-u)u$ gives a rank-one shift of the compressed operator. Its characteristic polynomial on the full vertex space is
$$
\operatorname{charpoly}(D)=\lambda^{n-257}(\lambda+c)^{256}(\lambda-256c),
\qquad c=(n-u)/2>0.
$$
For a survivor of weight $w$, the transmission is $(dn+T(d-2w))/2$. There are survivors at different weights and $T>0$.

## Falsifier

The induced graph must have actual shortest-path distance, three distinct real distance eigenvalues including zero, and unequal row sums. The geodesic argument verifies the metric. The characteristic polynomial and $n>257$ verify the spectrum and exclude both named graph orders. The transmission formula gives the unequal row sums.

## Evidence

The theorem `result` proves the literal negation of `claim` using the finite connected witness and the two isomorphism-invariant order exclusions. Its admission basis is `open-problem-resolution` under #38077. Its utility is `certified-instance` with `basis=refutes`. [Lean source](../D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.scribe.cs)

## Triage

### What the settlement shows

- **Proved in Lean.** The punctured cube supplies a graph outside the two named isomorphism classes. Its distance spectrum is $\{-c,0,256c\}$ with multiplicities $256,n-257,1$, and its transmission varies with vertex weight. [Refutation source](../D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.lean)
- **Consequence of the construction.** All odd-weight words survive, including two complements since the coordinate count is even. Their distance is 256 and every cube distance is at most 256. This gives a diameter-256 counterexample. [Cube metric proof](../D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/CubeMetric.lean)
- **Source scope.** Theorem 1.3 still classifies the stated diameter-two equitable switches. Whether its conclusion holds for all diameter-two graphs in the Section 4 class remains open in this dossier. [Theorem 1.3](https://arxiv.org/pdf/2611.00126v1#page=3)

## ASSUMED-UNVERIFIED

Literature completeness beyond the searches in the preregistration. [Issue #38077](https://github.com/the-omega-institute/trureturing/issues/38077)
