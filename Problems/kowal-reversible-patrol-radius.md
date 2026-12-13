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

Lean checks the triod parameters and the full cop trace formed by concatenating
the trials. Every legal cop trace admits an infinite radius-zero evasion. A
finite family of nonempty sets certifies that legal evasion histories exist
at every horizon. Finite branching gives an infinite history, and the robber
can replay its moves by turn number using a legal observable strategy.

## Triage

At radius one, touring the four middle vertices via the centre guarantees
capture. The two exact radii on this tree are therefore
$\tilde\rho_1(G)=0<1=\tilde\rho(G)$. This refutes the universal equality in
Section 4. On this tree the upper bound in Theorem 3 is also strict, since
$\tilde\rho_1(G)=0<\lfloor t_G/2\rfloor=1$. The general formula for the
almost-sure radius and the question of attaining the bound on other trees
remain open here.
[Lean refutation](../D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol.lean) ·
[Theorem 3](https://arxiv.org/html/2612.04414v3#Thmtheorem3)
