# Poisson deficit tail

## Abstract

Uniform truncation of an infinite Poisson deficit product

**Theorem 1.1 (A summable bound for omitted factors).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail.poisson_deficit_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail.poisson_deficit_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive widths a and h. For each natural index i, let γᵢ be a real center, mᵢ a natural multiplicity and rᵢ a depth in [0, 1]. Write Pₐ(t) = a / (π(t² + a²)) and assume that the sum of mᵢPₐ(γᵢ) is finite. The factor at t is fᵢ(t) = (1 − rᵢ / (1 + ((t − γᵢ)/h)²))^mᵢ.

For every finite set F of indices, subtract the full infinite product of the factors from their product over F. This difference is integrable against Pₐ(t) dt. Its integral divided by h lies between zero and π(1 + h/a) times the sum of mᵢrᵢPₐ(γᵢ) over the indices outside F.

An omitted factor contributes at most its individual loss. Dominated convergence transfers this comparison from finite supersets to the full product. The Poisson average of a shifted Cauchy density of width h equals the density of width a + h evaluated at the center. This follows by applying the boundary mean formula to the normalized resolvent and taking its real part. The ratio between the densities of widths a + h and a is bounded above by 1 + h/a.

The bound applies to repeated centers. For 0 < h ≤ a it is uniform over all depths and tends to zero as the retained sets exhaust the indices. This comparison controls the omitted contribution in the small-damping limit for a zero product.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail.poisson_deficit_tail`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy](ActualShiftedXiEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy](HalfPlanePoissonEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap](ZeroDeficitOverlap.md)
- Dependency: [D5/S3/Factorization/JordanCototientRecordLimitInfinity](../../Factorization/JordanCototientRecordLimitInfinity.md)
