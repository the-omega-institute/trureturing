---
slug: khandhawit-threshold-second-pair-nonattainment
bibkey: khandhawit2026minimumareaconvexhulls
doi: null
url: https://arxiv.org/abs/2612.00211v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.result
---

# Nonattainment at Khandhawit's second threshold pair

## Problem

Tirasan Khandhawit asks in *Minimum-Area Convex Hulls of Three Objects and Moser's Worm Problem*, Theorem 2.7:

> At $a=a_c$, it remains open whether the second pair $(\phi_\times(a_c),\theta_*(a_c))$ minimizing the angular bound also admits a placement of hull area $A_*(a_c)$.

[arXiv:2612.00211v1, p. 17](https://arxiv.org/pdf/2612.00211v1#page=17) · [Issue #46345](https://github.com/the-omega-institute/trureturing/issues/46345)

## Motivation

At the analytic threshold, the angular lower bound has two reduced minimizing pairs. The source constructs a placement attaining the bound at the diagonal pair. The question concerns attainment at the other pair.

## Gap

The angular bound depends on directions alone. Its equality cases constrain the possible directions for an attaining placement. The relative translations must also satisfy the equality conditions for the hull area.

## Route

Use $b=(1-a)/2$ and $A_*=\cos(\pi/6-\theta)/4$. The threshold satisfies $15/32<a<1/2$, $0<\theta<\pi/6$, and $\theta<\phi<\pi/6$. Its equations are

$$
\begin{aligned}
2\cos(\pi/6-\theta)-2(1-a)\cos\theta &= \sqrt{3}a,\\
2\sin\phi &= \cos(\pi/6-(\phi-\theta)),\\
(a/2)\sin\phi+(b/2)\cos\phi &= A_* .
\end{aligned}
$$

The third equation is (44), and its existence follows by the intermediate value theorem. The four physical angle lifts follow from shifts by $(\pi,\pi/3)$ and simultaneous sign reversal within $\phi'\in[0,\pi)$ and $\theta'\in[0,2\pi/3)$. The proof transfers physical hulls to rectangle coordinates by a measure-preserving rotation and coordinate map. Height equality determines the hull, and weighted-width equality gives incompatible rectangle contacts.

## Falsifier

A placement with arbitrary translations of the side-$1/2$ equilateral triangle and the $a$ by $b$ rectangle relative to the fixed unit segment would witness the claim if its physical angles belonged to the second reduced class and its convex hull had Lebesgue area exactly $A_*$.

## Evidence

The formal result is `D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment.result : ¬ secondPairAttainmentClaim`. [Lean source](../D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment.scribe.cs)

## Triage

The refutation concerns only attainment at the second reduced pair at $a=a_c$. Attainment at the diagonal pair and the minimum value in the source are separate results.

### What the settlement shows

The obstruction is equality rigidity. Equal height forces the four-generator hull, and equal weighted width forces rectangle contacts on the lower supporting lines. Those contacts require the rectangle height to equal a value strictly above $(1-a)/2$, so the second pair cannot attain the threshold area. The source's diagonal placement and sharp minimum remain intact. The result applies to the four physical angle lifts represented by the reduced angle class and all translations of the triangle and rectangle.

## ASSUMED-UNVERIFIED

The source identification is specific to arXiv v1. The treatment of this question in later versions and independent publications is unverified.
