---
slug: baril-et-al-conjecture-3-1
bibkey: barilhasslerkirgizovramirez2025grandzigzag
doi: 10.54550/ECA2025V5S1R6
url: https://arxiv.org/abs/2402.04851v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Probability/HePostRenewalLimit.tendsto_normalized_queue
---

# Baril et al., Conjecture 3.1 on the mean length of grand zigzag knight bridges

## Problem

“An asymptotic approximation for the expected number of steps of a grand
zigzag knight’s path ending on the x-axis of size $n$ is
$\frac{1+\sqrt5}{2\sqrt5}\cdot n$.” The preceding sentence says “Based
on Mathematica calculations, we suspect that the behavior is the same
for odd sizes.” [Journal, §3.3, p. 11](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=11)
· [arXiv v2, Conjecture 3.1](https://arxiv.org/html/2402.04851v2#S3.Thmconjecture1)

Write $Z_{n,0}$ for all ordered sequences of moves $(1,\pm2)$ and
$(2,\pm1)$ from $(0,0)$ to $(n,0)$ with alternating vertical signs.
Either initial sign is permitted. The model permits negative heights
and intermediate axis visits. For a uniform path from a nonempty fiber,
write $K_n$ for its number of moves. The assertion is
$\lim_{n\to\infty}\mathbb E[K_n]/n=(1+\sqrt5)/(2\sqrt5)$ over natural
sizes. The fibers are nonempty for every $n\ge4$.
[Preregistration #45908](https://github.com/the-omega-institute/trureturing/issues/45908)

## Motivation

As in the He–Post fixed-endpoint queue limit, conditioning on an exact
endpoint changes the finite sums that govern the asymptotics. Here the
fixed horizontal size and endpoint altitude select the step-count weights.
[He–Post normalization](../D5/S3/Combinatorics/Probability/HePostRenewalLimit.lean)

## Gap

Theorem 3.4 already settles the even sizes. The odd sizes use different
binomial factors in Theorem 3.3. The bounded prior-art screen identified
the source and related models and found no exact solution of the
odd-size case. [Source and search scope](../Library/RecurrenceAlgebraic/barilhasslerkirgizovramirez2025grandzigzag.md)

## Route

For a fixed first sign, choose the positions of the horizontal-two moves
within each alternating class. At length $k$ their two counts are
$(n-k)/2+(n\bmod2)$ and $(n-k)/2-(n\bmod2)$ on the admissible support.
Reflection makes the two sign counts equal. Adjacent weights in this
support satisfy a two-step identity whose boundary terms vanish. Write
$\alpha=(1+\sqrt5)/(2\sqrt5)$ and $x=k/n$. The difference of the limiting
coefficients, $(2x-1)^4-x^2(1-x)^2$, equals
$(x-\alpha)D(x)$ for $D(x)=5(x-1+\alpha)(3x^2-3x+1)$. Testing the
finite identity against $1/D$ bounds the mean error uniformly in parity.
The admissible length $k=n-2(n\bmod2)$ gives a nonempty fiber for $n\ge4$.

## Falsifier

A fixed $\varepsilon>0$ and arbitrarily large sizes for which
$|\mathbb E[K_n]/n-\alpha|\ge\varepsilon$ would falsify the conjecture.
Table 1's altitude-zero row and Figure 3's six size-seven paths check the
model and weight conventions. [Journal, p. 7](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A6.pdf#page=7)

## Evidence

The declaration leading_term_limit uses the finite type of literal paths
and the uniform mean of their move counts. It establishes convergence on
the full natural sequence. The proof also establishes eventual
nonemptiness and uses a bound of $1648/n$ for the normalized error.
[Lean source](../D5/S3/Combinatorics/Zigzag/BarilKnightPathLeadingTerm.lean)

## Triage

Tier 1. The proved limit supplies the odd leading term missing from the
published proof. The same finite identity handles both parities and gives
a bounded absolute error for the unnormalized mean. The subleading
constant and distributional limits are outside the registered claim.
[Preregistration #45908](https://github.com/the-omega-institute/trureturing/issues/45908)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search remains
unverified. The OpenAlex citing-work list was unavailable.
[Source note](../Library/RecurrenceAlgebraic/barilhasslerkirgizovramirez2025grandzigzag.md)
