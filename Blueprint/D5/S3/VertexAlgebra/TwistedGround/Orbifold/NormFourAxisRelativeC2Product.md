# Minus-One Products Modulo Relative C2

## Abstract

The actual minus-one iterate reduces to composition on relative C2 classes.

**Theorem 1.1 (The fixed minus-one product acts by composition modulo relative C2).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume det(D.G) is a unit, B(a,a) = 4, and s² = 1. Take two axis vacuum descendants u and v and an odd twisted state m. The minus-one mode of the actual fixed product u_(−1)v on m has the same relative C2 class as ρ(u,−1)ρ(v,−1)m.

In the fixed-source Borcherds iterate, both families have finite support. The first family at i = 0 gives the composition. At i > 0 its outer index is −1−i ≤ −2, and the second family's outer index is −2−i for every i. Their classes vanish by `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem`. Dong, Li, and Mason use this type of mode reduction in arXiv:q-alg/9703016v2, §12.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2.higher_mode_mem`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product.minus_one_iterate_mod`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2](NormFourAxisRelativeC2.md)
