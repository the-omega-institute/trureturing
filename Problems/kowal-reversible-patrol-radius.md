---
slug: kowal-reversible-patrol-radius
bibkey: kowal2026reversiblepatrol
doi: 10.48550/arXiv.2612.04414
url: https://arxiv.org/abs/2612.04414v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol
---

# Kowal's question on the almost-sure patrol radius

Kowal asks whether the sure and almost-sure capture radii agree on every tree with
$\lfloor t_G/2\rfloor = \lfloor\mathcal L_G/2\rfloor$. Here $\mathcal L_G$ is the
largest induced-triod size and $t_G$ is the minimum eccentricity among triods of that
size. The conclusions also ask whether the pointwise upper bound
$\tilde\rho_1(G) \le \lfloor t_G/2\rfloor$ is tight.
[Section 4](https://arxiv.org/html/2612.04414v3#S4) · [Section 6](https://arxiv.org/html/2612.04414v3#S6)

The nine-vertex tree with four arms of length two has $\mathcal L_G=t_G=2$.
The fixed patrol takes the excursions D, B, A, B, C. Two independent fair bits
select a way to go from A through B and then to D, A, A or C, respectively.
The robber's complete observations agree on these four choices until the cop
leaves the centre for the final sweep. A surviving robber occupies one of the three
possible destination arms. Sweeping that arm captures the robber. The probability
of surviving $n$ trials is at most $(3/4)^n$, uniformly over legal robber strategies.

The [Lean witness](../D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol.lean)
proves the exact triod parameters, legality of the patrol and almost-sure capture
at radius zero. Kowal's Theorem 2 gives the sure radius
$\lfloor\mathcal L_G/2\rfloor=1$ for this tree. Since radii are natural numbers,
the almost-sure radius is zero and both comparisons are strict on the same tree.
[Theorem 2](https://arxiv.org/html/2612.04414v3#Thmtheorem2)
