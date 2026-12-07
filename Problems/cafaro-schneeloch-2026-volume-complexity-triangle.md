---
slug: cafaro-schneeloch-2026-volume-complexity-triangle
bibkey: cafaroschneeloch2026qubitcomplexity
doi: 10.48550/arXiv.2612.02111
url: https://arxiv.org/abs/2612.02111v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result
---

# The triangle inequality for Cafaro–Schneeloch volume complexity

## Problem

The examples in §V.2.2 satisfy the triangle inequality. After equation (115) the authors leave its general validity and the conditions for validity unsettled. For a single normalized qubit evolution, ask whether $C(a,c)\le C(a,b)+C(b,c)$ for every ordered triple $a<b<c$. [Versioned paper, p. 23](https://arxiv.org/pdf/2612.02111v1#page=23)

## Motivation

The triangle inequality would bound the complexity of a full segment by the complexities of two successive subsegments with their own normalizers and start times.

## Gap

The closed Lean claim quantifies over a state, one Hamiltonian, its angular readouts and all ordered real triples. It imposes global $C^1$ regularity of the state, continuity and pointwise Hermiticity of the Hamiltonian, the normalized Schrödinger equation with $\hbar=1$, and equation (3)'s amplitude and argument readouts in the pole-free branch $0<\theta<\pi$, $0\le\phi<2\pi$. It also requires pairwise distinct endpoint rays, variation of both coordinates on each closed segment and positive normalizers. A witness in this restricted class refutes the unrestricted triangle inequality wherever the source includes that class. [Issue #38466](https://github.com/the-omega-institute/trureturing/issues/38466)

## Route

Put $s(u)=3u^2-2u^3$ and $S(u)=s(\max(0,\min(1,u)))$. For all real $t$ take $q(t)=S(4t)-S(4(t-1))/2$, $\theta(t)=\arccos(1/2-q(t))$ and $\phi(t)=q(t)$. The first column of the unitary with rows $(\cos(\theta/2),-\sin(\theta/2))$ and $(e^{i\phi}\sin(\theta/2),e^{i\phi}\cos(\theta/2))$ is in the source gauge. This matrix $U$ is $C^1$ and $H=iU' U^*$ is continuous and Hermitian even at the joins.

Integrating the density $\sqrt{\sin^2\theta/16}$ over the rectangle from $(\theta(a),\phi(a))$ to $(\theta(t),\phi(t))$ gives $(q(t)-q(a))^2/4$. Its time integral divided by $b-a$ is the mean area for $[a,b]$. The normalizer uses separate coordinate extrema over $[a,b]$.

## Falsifier

| Segment | Polar image | Azimuthal image | Mean area | Normalizer | Complexity |
| --- | --- | --- | ---: | ---: | ---: |
| $[0,1]$ | $[\pi/3,2\pi/3]$ | $[0,1]$ | $59/280$ | $1/4$ | $11/70$ |
| $[1,2]$ | $[\pi/2,2\pi/3]$ | $[1/2,1]$ | $59/1120$ | $1/16$ | $11/70$ |
| $[0,2]$ | $[\pi/3,2\pi/3]$ | $[0,1]$ | $33/224$ | $1/4$ | $23/56$ |

The first-component probabilities at $0,1,2$ are $3/4,1/4,1/2$, so no pair differs by a unit complex scalar. The normalizer for $[0,2]$ equals the one for $[0,1]$. The second segment spends most of its time at $q=1/2$, where the rectangle from $q(0)=0$ is smaller than the first segment's plateau rectangle. The second segment also starts at $q(1)=1$ and has its own smaller normalization rectangle. Consequently the full-segment complexity exceeds the sum by $27/280$.

## Evidence

`CafaroSchneelochTriangleRefutation.exactFigures` proves the three rows of area and complexity values from the definitions. The fixed trajectory theorem consumes those rows to prove the strict violation, and `CafaroSchneelochTriangleRefutation.result` has type `¬ claim`.

## Triage

The typed counterexample addresses the universal inequality in §V.2.2. Sufficient conditions for the inequality and a theorem over variable ramp widths remain open here.

## ASSUMED-UNVERIFIED

The cited question was checked against its versioned paper. Literature priority and a classification of sufficient conditions are unverified. The all-real, pole-free chart and the fixed ramp width are the scope of the checked witness.
