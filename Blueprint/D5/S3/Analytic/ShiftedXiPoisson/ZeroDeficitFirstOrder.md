# First-order Poisson deficit coefficient

## Abstract

Uniform first-order localization of the infinite Poisson deficit product

**Theorem 1.1 (The sum of the localized masses).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder.poisson_deficit_first_order`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder.poisson_deficit_first_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive Poisson width a, pairwise distinct real centers γᵢ indexed by the natural numbers, and natural multiplicities mᵢ. Assume that the sum of mᵢPₐ(γᵢ) is finite, where Pₐ(t) = a / (π(t² + a²)). Put Dₘ,ᵣ(u) = 1 − (1 − r/(1+u²))^m.

For positive h, the integral against Pₐ(t) dt of one minus the product of the factors 1 − Dₘᵢ,ᵣ((t − γᵢ)/h), divided by h, converges as h decreases to zero to the sum of Pₐ(γᵢ) times the integral of Dₘᵢ,ᵣ over the real line. Convergence is uniform for r in [0, 1].

For a finite initial segment the difference between the sum of its deficits and the deficit of the product lies between zero and the sum of their pairwise products. The weighted pair integrals, after division by h, are bounded by a finite constant times h². This gives the finite limit from the single-center localization theorem. The uniform truncation bound controls the product tail, and each limiting mass is bounded by πmᵢPₐ(γᵢ). The two summable tails permit the finite cutoff to tend to infinity.

The centers need no uniform positive separation and the multiplicities need no uniform bound. Coincident centers must be grouped before using the additive coefficient.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder.poisson_deficit_first_order`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit](SingleZeroDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap](ZeroDeficitOverlap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail](ZeroDeficitTail.md)
- Dependency: [D5/S3/Factorization/JordanCototientRecordLimitInfinity](../../Factorization/JordanCototientRecordLimitInfinity.md)
