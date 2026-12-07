---
bibkey: perkovicplacke2026linearconstraints
authors: Domagoj Perković and Benedikt Placke
year: 2026
title: On the Structure of Translation-Invariant, Linear Constraint Models in Two Dimensions
doi: null
url: https://arxiv.org/pdf/2612.00406v1
claim: Definition 2.4 specifies fractal generators as nonzero Laurent multipliers of nonzero cokernel classes. Remark 2.11 asks about exponential flipped-bit growth in the construction in Appendix C.
strata_touched:
  - D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome
  - D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds
  - D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight
license: citation-only
triage: anchor
---

# Flipped-bit growth in the fractal excitation family

Remark 2.11, page 12 of arXiv:2612.00406v1, reads:

> Numerically, we observe that there always exists a choice of excitation for
> which the number of flipped bits in $E_r$ grows exponentially with $r$.

Definition 2.4 and Appendix C specify the excitation map, the cokernel
obstruction, and the family $E_r=f^{2^r-1}p$. The Laurent module counts finite
configurations on the infinite lattice. A bit or a check carries both its
type and its site.

For a check pattern $e$ with multiple sites, Frobenius dilates the exponents
of $f$. Each translated copy of $e$ keeps its shape. The supports can
overlap at small $r$. For $H=f=1+x$ and $p=e=1+x+x^2$, the labelled syndrome
weights at $r=0,1,2$ are $2,4,6$. The unshifted $e$ is outside the image
by evaluation at $x=y=1$. The uniform bound
$|\operatorname{supp} f|\,\operatorname{wt}(e)$ holds at every level and
becomes equality when $2^r$ exceeds the max-norm spatial diameter of $e$.
The separated copies have Euclidean diameter of order $2^r$ by the
max-norm separation bound and the Euclidean triangle inequality.
The uniform weight bound suffices in the construction barrier recurrence
in Appendix C.

For the support-path argument, see also Bravyi and Haah, *On the Energy
Landscape of 3D Spin Hamiltonians with Topological Order*, Theorem 3 and
its proof, and Haah, *Lattice Quantum Codes and Exotic Topological Phases
of Matter*, §6.2. Those arguments treat stabilizer models with
topological-order, no-strings, and scale hypotheses.
[Bravyi and Haah, arXiv:1105.4159v1](https://arxiv.org/pdf/1105.4159v1) · [Haah, arXiv:1305.6973v1](https://arxiv.org/pdf/1305.6973v1)

## Verified locator

Source: https://arxiv.org/pdf/2612.00406v1

Definition 2.4, Remark 2.11 (p. 12), and Appendix C.
