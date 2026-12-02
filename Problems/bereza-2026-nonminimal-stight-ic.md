---
slug: bereza-2026-nonminimal-stight-ic
bibkey: berezaslomczynskiszymusiak2026orthocentric
doi: 10.48550/arXiv.2608.00809
url: https://arxiv.org/abs/2608.00809v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift
---

# The geometry of nonminimal s-tight IC measurements

## Problem

Piotr Bereza, Wojciech Słomczyński and Anna Szymusiak ask in §8.4(i), printed p. 30, “Which geometric configuration plays the role of the orthocentric simplex for non-minimal s-tight IC measurements?” Fix the real Euclidean state space, a compact convex state body with zero in its interior, and all n labelled outcomes with n > dim H + 1. Proposition 2 requires dual-body membership, strictly positive weights cᵢ summing to one, and weighted closure. Definitions 3 and 6 give the strict scaling and spanning conditions. [Versioned question](https://arxiv.org/pdf/2608.00809v1#page=30) · [Exact target #38446](https://github.com/the-omega-institute/trureturing/issues/38446)

## Motivation

With more labels than a simplex in H has vertices, a lift to dimension n−1 retains every label and supplies the barycentric interpretation of strict scalability.

## Gap

Theorem 4.10 of Heineken, Morillas and Tarazaga gives the regular simplex projection for balanced Parseval frames. The measurement problem asks for the corresponding equivalence with positive, possibly unequal barycentric coordinates and the prescribed weights cᵢ for the original dual-body outcomes. [Balanced-frame antecedent](https://arxiv.org/pdf/1904.00920v3#page=9)

## Route

For strictly positive scalings sᵢ with bound A, the normalized synthesis map T sends eᵢ to sᵢψᵢ/√A and satisfies TT* = I. Normalize the positive vector with entries cᵢ/sᵢ to u. Closure gives Tu = 0. In u⊥ take pᵢ = uᵢ² and Rᵢ = √A‖(cⱼ/sⱼ)ⱼ‖(eᵢ/uᵢ−u). These vertices are affinely independent and have positive barycentric coordinates p at the interior orthocentre zero. Their signed Gram matrix is σ(δᵢⱼ/pᵢ−1) for σ > 0. The restriction Q of T has QQ* = I and Q Rᵢ = (cᵢ/pᵢ)ψᵢ. The adjoint is an isometry, and Q*Q is the orthogonal projection onto its range.

Conversely the signed Gram entries imply that the weighted covariance Σᵢ pᵢ RᵢRᵢ* sends each vertex to σRᵢ. The vertices span the lift space, so the covariance is σI. Transport through Q and Q* gives the tight-frame identity with scalings cᵢ/√pᵢ.

## Falsifier

Either direction would fail if a permitted labelled measurement violated the equivalence. The quantifiers include coincident and zero measurement vectors and retain their labels throughout.

## Evidence

The Lean endpoint `nonminimal_strictSTightIC_iff_simplexLift` proves both directions with actual Euclidean convexity, dual-body membership, normalized positive weights, labelled spanning, and the nonminimal inequality. The witness includes affine independence, dimension, positive barycentrics, interior, signed Gram, orthocentricity, acuteness and the coisometry and projection identities. [Source definitions and orthocentre criterion](https://arxiv.org/pdf/2608.00809v1)

## Triage

Theorem. The lift characterizes strict scalability for the fixed measurement. State-space realisability and instruments are separate questions in §8.4(ii)–(iii).

## ASSUMED-UNVERIFIED

Complete later literature and historical priority remain unverified.
