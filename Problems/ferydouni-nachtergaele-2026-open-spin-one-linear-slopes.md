---
slug: ferydouni-nachtergaele-2026-open-spin-one-linear-slopes
bibkey: ferydouninachtergaele2026temperleylieb
doi: 10.48550/arXiv.2609.38074
url: https://arxiv.org/abs/2609.38074v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.result
---

# Ferydouni–Nachtergaele open spin-one slope conjecture

## Problem

Robert Ferydouni and Bruno Nachtergaele define $\mu_1^\pm(L)$ in Eq. (6.10) as the one-sided derivatives at $\varepsilon=0$ of the spacing $\zeta_1(\varepsilon,L)$ between levels $D_L$ and $D_L+1$, counted with multiplicity in increasing order. In the paragraph following Eq. (6.10), after referring to Figure 5 for open boundaries, they write, “We conjecture the magnitude of $\mu_1^\pm(L)$ grows linearly in $L$.” [arXiv:2609.38074v1, §6.2.1](https://arxiv.org/html/2609.38074v1#S6.SS2.SSS1)

The Lean proposition quantifies over every natural chain length $L\ge2$. It asserts $0<D_L<3^L$ and existence of both one-sided derivatives of the source spacing. It also asserts that there is a single real $a\in[1/2,1]$ such that $\mu_1^+(L)/L\to-a$ and $\mu_1^-(L)/L\to a$ as $L\to\infty$.

## Motivation

At zero perturbation the singlet Hamiltonian has a degenerate ground space and a positive gap. The authors' slope conjecture quantifies how quickly the adjacent ordered levels approach one another as the perturbation leaves zero on either side. A common limiting density gives the same leading coefficient in the two slope magnitudes.

## Gap

Table 2 and Figure 5 provide finite-size data. The preregistered search found no settlement in the arXiv, citation, D5, and pinned Mathlib material it checked. The general ordered-eigenvalue perturbation tools leave open the large-length comparison of triplet compressions on the ground and first-excited spaces. [Search and formal preregistration #27269](https://github.com/the-omega-institute/trureturing/issues/27269)

## Route

1. The magnetic words use the order $-1,0,1$. The singlet has coefficients $+1,-1,+1$ and its projector has normalization $1/3$. The spin-one projector is half the identity minus half the swap. Conservation of total magnetic weight and the ladder transitions give the two-site Casimir action and identify its eigenvalue-two space with the spin-one summand.
2. The Hamiltonian sums the singlet projector minus $\varepsilon$ times the spin-one projector over the $L-1$ open bonds. The base-three reindexing preserves the kernel dimension and characteristic polynomial. Taking the adjacent ordered eigenvalues at zero-based indices $D_L-1$ and $D_L$ therefore gives the spacing in the source, including multiplicities.
3. Isolated-cluster endpoint expansions with quadratic errors yield both slopes as differences of extrema of the triplet compressions. Joining ground states gives the ground density by subadditivity. A bilinear insertion estimate gives a lower comparison for the maximal excited compression, and the fixed-block estimate supplies the matching upper comparison. Polarized insertion bounds the minimal excited compression uniformly, so its normalized limit is zero.

## Falsifier

A mismatch in boundary conditions, perturbation sign, eigenvalue index or multiplicity would break the correspondence to Eq. (6.10). A failure of the two one-sided slope limits at any integer $L\ge2$, or two different limiting slope magnitudes after division by $L$, would falsify the formal claim.

## Evidence

The declaration `Trureturing.Quantum.FerydouniNachtergaeleLinearSlopes.result : claim` is in `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.lean`. Its statement identity is `sha256:ee653e4606423bca634ff9384029db42f63e05a997a4978894094f3464d45925`. The compiled axiom closure is `Classical.choice`, `Quot.sound`, and `propext`.

The canonical record is `Golden/Frozen/state/D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.lean.json`. The typed Scribe resolution points to this dossier. [Delivery #39054](https://github.com/the-omega-institute/trureturing/pull/39054)

## Triage

Tier 1 open problem with preregistration in [#27269](https://github.com/the-omega-institute/trureturing/issues/27269). Resolution `proved`.

- **Proved.** The two derivatives exist for every $L\ge2$ and have the common limiting magnitude per site stated above. The length-indexed theorem also gives $L/4\le-\mu_1^+(L)\le L-1$ and $L/4\le\mu_1^-(L)\le L-1$ for $L\ge150$.
- **Computed in the source.** Table 2 reports open- and periodic-chain slopes for $L=3,4,5,6,7$.
- **Unresolved here.** The value of $a$, the thermodynamic spacing at fixed nonzero perturbation, and slope analogues for periodic boundaries or higher spin lie outside the settlement. The proof takes the one-sided derivative at fixed length before taking the length limit.

## ASSUMED-UNVERIFIED

The literature result is bounded to the sources and search coverage recorded in the preregistration.
