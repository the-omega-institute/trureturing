---
bibkey: aireskahn2025balancingextensions
authors: "Max Aires and Jeff Kahn"
year: 2025
title: "Balancing Extensions in Posets of Large Width"
doi: "10.48550/arXiv.2509.11549"
url: "https://arxiv.org/html/2509.11549v1#S12.E66"
claim: "Conjecture 12.8 asks for a bound on the variance of a marked coordinate of a uniform point of a finite order polytope in terms of its mean and expected insertion window."
strata_touched:
  - D5/S3/Combinatorics/Poset/OrderPolytope/AiresKahnVariance
license: "Citation only"
triage: anchor
---
<!-- GID: D5/L/Convexity/aireskahn2025balancingextensions -->
# Coordinate variance and the insertion window

Conjecture 12.8, equation (66), asks for the following inequality for every
finite poset and every marked element \(x\).

$$
\operatorname{Var}(F(x))
\leq \frac{\operatorname{Win}(x)H(x)(1-H(x))}{2+\operatorname{Win}(x)}.
$$

Here \(F\) is uniform on the order polytope, \(H(x)\) is the coordinate mean,
and \(\operatorname{Win}(x)\) is the expected length between the closest
strict predecessor and successor coordinates, using zero and one for empty
predecessor and successor sets respectively.

The paper gives equality when the elements incomparable to \(x\) have no
comparisons with the remaining elements. In that case the order polytope
factors. In the remaining block of size \(m\), the marked element has fixed
rank \(u\) in every linear extension. Its coordinate has the
\(\operatorname{Beta}(u,m+1-u)\) law and the expected window is \(2/(m+1)\).

The Lean equality theorem for (66) proves the converse on the same
uniform order-polytope law. Equality occurs exactly under the factorization
condition above. A cross-comparison gives a positive-volume increase of the
corrected deletion mass and forces strict inequality.

## Verified locator

- https://doi.org/10.48550/arXiv.2509.11549
- https://arxiv.org/html/2509.11549v1#S12.E66
- Section 3 defines the order-polytope coordinate, its mean and its window. Section 12 states Conjecture 12.8.
