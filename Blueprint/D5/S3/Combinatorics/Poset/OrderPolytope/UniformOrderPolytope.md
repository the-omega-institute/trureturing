# Variance under normalized order-polytope volume

## Abstract

Normalized order-polytope volume satisfies the marked-slice moment identities.

**Theorem 1.1 (Variance under normalized order-polytope volume).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope.variance_le_window_of_uniform_orderPolytope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope.variance_le_window_of_uniform_orderPolytope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order polytope consists of monotone real functions with every coordinate in the closed unit interval. Positive finite Lebesgue volume supplies a probability measure. Splitting off the marked coordinate preserves volume, and every interior marked slice has positive volume. Fubini's theorem on the insertion interval gives both gap means and the quadratic gap identity required for the normalized variance estimate.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope.variance_le_window_of_uniform_orderPolytope`
- Dependency: [D5/S3/Combinatorics/Poset/OrderPolytope/ConditionalWindow](ConditionalWindow.md)
