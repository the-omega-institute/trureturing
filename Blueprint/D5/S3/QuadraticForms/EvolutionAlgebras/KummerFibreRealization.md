# Central Kummer fibres of paired products

## Abstract

Explicit central Kummer data realize the fibres of scaled paired graph automorphisms.

Let Q be a finite group and let a length code label its right Cayley subdivision. Take arity m ≥ 2 and write n = m − 1 and x(v) for the origin of a vertex v. Fix normalized Kummer data (s,c) over a commutative ring K. The row unit at v is the inverse of s(x(v)). The terminal edge of a chain from x to xt carries c(x,t). The other edges have weight one and all weights outside the support vanish.

The construction realizes the fibres specified by these given data. The comparison with arbitrary fppf central extensions remains pending.

**Definition 1.1 (Central Kummer data).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Data`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Data` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unit s(1) is one. The unit-valued cocycle c is normalized and c(q,r)^n = s(qr)/(s(q)s(r)).

**Definition 1.2 (Parameters of a Kummer lift).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.liftParameters`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.liftParameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a coefficient map φ, a unit z with z^n = φ(s(q)) gives the phase zφ(c(q,x(v))) at v. Its power is the ratio of the row units at v and qv. The cocycle equation supplies compatibility on terminal edges, and ordinary edges preserve the origin.

**Theorem 1.3 (Composition of lifts).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2, the composite of the q-lift with coordinate z after the r-lift with coordinate y is the qr-lift with coordinate zyφ(c(q,r)).

**Theorem 1.4 (Change of coefficient ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2, applying a ring map to the output agrees with applying the transported lift to the mapped input coordinates.

**Theorem 1.5 (Kummer coordinates on permutation corners).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.classify_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.classify_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2 and an injective Cayley subdivision length code, the action on each nonzero canonical permutation corner has a unique quotient label q and a unique Kummer coordinate z in the corner ring. The projected action equals the lift of that point on both tags. The subdivision recovers q from the permutation. Unit weights propagate the phase comparison along weak paths, and normalization recovers z at the identity core. This classification permits a quotient label whose fibre has no base-field point.

**Theorem 1.6 (Simplicity over extension fields).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.simple_over`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.simple_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2, the scaled product is simple over any field receiving a coefficient map from K. The constant products form a basis over that field. Isolating one coordinate in a product shows that an absorbing submodule for the scaled product also absorbs the unscaled product. The strong connectivity of the subdivision then implies simplicity.

**Definition 1.7 (Quotient partition and scalar).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Points`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Points` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A point consists of a complete orthogonal idempotent partition e indexed by Q and a scalar z with zⁿ = Σ(q) e(q)φ(s(q)).

**Definition 1.8 (All automorphisms over a coefficient ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.pointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.pointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2 and an injective Cayley subdivision length code, assembly gives a bijection between partition-and-scalar points and automorphisms. Assembly acts on each corner by the corresponding Kummer lift. Conversely the canonical permutation idempotents and the unique local coordinates reconstruct the partition and scalar.

**Theorem 1.9 (Change of coefficient ring on all points).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2, mapping both the idempotents and scalar commutes with assembly on coordinates.

**Theorem 1.10 (Composition on partitions).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convolve the two quotient partitions. Multiply the two scalars by the sum of φ(c(q,r)) weighted by the common refinement idempotents e(q)f(r). For m ≥ 2, the resulting point assembles to the composite automorphism.

**Definition 1.11 (Affine representation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoin a root of Zⁿ − s to the algebra of functions Q → K, with s viewed as a function on Q. For m ≥ 2 and an injective Cayley subdivision length code, its K-algebra maps to a coefficient algebra correspond to automorphisms of the scaled product.

**Theorem 1.12 (Naturality of affine representation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2 and an injective Cayley subdivision length code, postcomposing a point of the coordinate algebra with a coefficient algebra map commutes with the automorphism on each input and output coordinate.

**Theorem 1.13 (Affine convolution).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2 and an injective Cayley subdivision length code, convolution of algebra maps, given on their partitions and scalars by the refinement formula, corresponds to composition of the associated automorphisms.

For K = F₂(u), Q cyclic of order two with nonidentity element t, and arity three, take s(t) = u and c(t,t) = u⁻¹. The integer degree of a nonzero rational function doubles under squaring, so the t-fibre is empty over K. In the square-zero extension of K[v]/(v² − u) by ε, the two distinct coordinates v and v(1 + ε) belong to that fibre. Each squares to the identity under the cocycle law, and their product has scalar 1 + ε.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Data`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.Points`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.affineAut_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.assemble_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.classify_fibre`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.liftParameters`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.lift_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.pointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.simple_over`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor](PairedDigraphAutomorphismFunctor.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph](ScaledWeightedPairedDigraph.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization](WeightedPairedCocycleRealization.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints](WeightedPairedConstantPoints.md)
