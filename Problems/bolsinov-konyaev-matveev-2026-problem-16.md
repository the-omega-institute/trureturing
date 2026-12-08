---
slug: bolsinov-konyaev-matveev-2026-problem-16
bibkey: bolsinovkonyaevmatveev2026nijenhuis
doi: 10.48550/arXiv.2611.39065
url: https://arxiv.org/abs/2611.39065v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection
---

# Bolsinov–Konyaev–Matveev Problem 16

## Problem

“What happens when the solution hits the border λ₂ = 0? The conjecture is that it reflects, like in billiards.” The question appears in the real case of §4.3, with m(s) = s and c a real monic quintic with five distinct real roots and c(0) > 0. [Published statement, p. 32](https://arxiv.org/pdf/2611.39065v1#page=32)

## Motivation

At the lower zero eigenvalue the original potential is singular. A local matching rule determines the outgoing configuration germ and specifies its dependence on the incoming levels and limiting tangential covector. The matching supplies local trajectory data relevant to Problems 15 and 20. [Related questions, pp. 31–33](https://arxiv.org/pdf/2611.39065v1#page=31)

## Gap

The ordered-wall result already gives a finite endpoint and local reflection for a strictly ordered original trajectory with two fixed levels and a witnessed lower-root limit. A left limit at a finite hit supplies that witness. The original companion Hamiltonian is also defined at repeated real roots when z ≠ 0. The registered original-domain reading asks whether the full equations and cofinal lower-root visits supply the fixed levels, strict final ordering and witnessed limit. [Ordered-wall supplier #40287](https://github.com/the-omega-institute/trureturing/pull/40287) · [Prospective registration](https://github.com/the-omega-institute/trureturing/issues/40193#issuecomment-7437794338)

## Route

Let η be a phase trajectory on a nonempty open real interval I, with η′ = σ X_H for σ ∈ {1, −1}, z ≠ 0 and w² − 4z ≥ 0 throughout I. For each ε > 0 and v ∈ I require t ∈ I with t ≥ v and |λ₂(t)| < ε. Take E and J to be the values of H = h₀ + g₁ and F = f₀ − g₂ at an interior time. The original equations conserve both integrals. The lower separation identity holds even at a repeated real root and gives a nonzero normal momentum near λ₂ = 0. A repeated root there would force a nonzero derivative of the nonnegative discriminant at its interior minimum. On the resulting strictly ordered strip λ₂ has nonzero derivative. An interior-minimum argument for λ₂² then gives an open final interval and a witness inside it for each eventual tolerance. The ordered-wall theorem applies on this interval, which has the same supremum as I.

## Falsifier

A trajectory with these hypotheses approaching a double-zero corner, or two outgoing germs with the same conserved levels and limiting tangential covector that differ arbitrarily close to the wall, would contradict the registered result. The germs use original Hamiltonian time with the integral clock of the lift.

## Evidence

The resolution is `D5/S3/Geometry/Nijenhuis/OriginalInput.problem16_real` with statement ID `sha256:b4ae6c39e63025c4a73a0d26ecf6a9f0b3a6829f6e367022b33a85b24421f5fb`. The input reduction is `D5/S3/Geometry/Nijenhuis/OriginalInput.ordered_input_from_cofinal`. The ordered local matching and physical agreement of the signed lifts are supplied by `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection` and `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`. [Prospective registration](https://github.com/the-omega-institute/trureturing/issues/40193#issuecomment-7437794338) · [Ordered-wall supplier #40287](https://github.com/the-omega-institute/trureturing/pull/40287)

## Triage

### What the settlement shows

- **Proved.** `D5/S3/Geometry/Nijenhuis/OriginalInput.problem16_real` gives a finite endpoint T = sup I, with λ₁ → a > 0, λ₂ → 0, and limiting upper separated momentum p from the left. The wall data satisfy p²/2 + c(a)/a = aE − J. The theorem allows any real monic quintic with c(0) > 0, including the paper’s quintics, and allows p = 0 and multiple roots of the separation polynomial at a.
- **Proved.** The same theorem supplies the incoming germ η(T − q), a unique compatible outgoing germ up to eventual equality for q > 0, and a regularized lift for each P with P² = 8c(0). The germs share E, J and limiting tangential covector −p dw. Their limiting projected velocity rays in original Hamiltonian time are the −σ and +σ orientations of (1, −a). The sheet agreement follows from `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`.
- **Proved.** The same theorem gives cubic clock coefficient c(0)/(6a²), transverse cusp coefficient 9c(0)/(2a²) for (−λ₂)³/q², and divergence of |πz| on both sides. The signed lift records uπz → −P/(2a). The divergence precludes a continuous finite extension in the original cotangent variables.
- **Open in this settlement.** Reachability without the cofinal approach hypothesis, the upper-zero branch, complex excursions, global scattering and the weak PDE continuation at the wall require additional arguments. [Problem 16 and surrounding questions](https://arxiv.org/pdf/2611.39065v1#page=32)

## ASSUMED-UNVERIFIED

The literature search bounds the priority claim to the sources recorded on the issue. The resolution uses the registered local reflection convention in original Hamiltonian time, with matching defined by the conserved levels and incoming tangential covector. [Literature search](https://github.com/the-omega-institute/trureturing/issues/40193) · [Registered interpretation](https://github.com/the-omega-institute/trureturing/issues/40193#issuecomment-7437794338)
