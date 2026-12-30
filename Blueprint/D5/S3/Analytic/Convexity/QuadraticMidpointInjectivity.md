# Quadratic injectivity and the midpoint derivative

## Abstract

For a vector-valued quadratic on real normed spaces, derivative kernels characterize collisions.

**Theorem 1.1 (Injectivity on an open convex set).**

Lean statement: `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.open_convex_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.open_convex_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a continuous bilinear map and add continuous linear and constant terms to its diagonal. On any open convex subset of the real normed domain, the resulting quadratic is injective exactly when its Fréchet derivative is injective at every point of the subset. The empty subset is included.

At a given point the derivative adds the two bilinear evaluations with one argument fixed there, together with the linear term. The difference of two quadratic values is exactly this derivative at their midpoint applied to their difference. Conversely, a nonzero kernel direction gives distinct points symmetric about its center with equal values. Scaling the direction puts both points in any given neighborhood of the center.

**Theorem 1.2 (Injectivity on a neighborhood).**

Lean statement: `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.locally_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.locally_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the domain is finite-dimensional, the quadratic is injective on some neighborhood of a given point exactly when its Fréchet derivative at that point is injective. The codomain can have arbitrary dimension.

The derivative varies continuously as a continuous linear map. Injective continuous linear maps from a finite-dimensional domain form an open set in the operator norm topology. Thus an injective derivative stays injective on a sufficiently small ball, where the open convex criterion applies.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.locally_injective_iff`
- Truth anchor: `D5/S3/Analytic/Convexity/QuadraticMidpointInjectivity.open_convex_injective_iff`
