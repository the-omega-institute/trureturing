# The embedded simple socle

## Abstract

The faithful action on the simple socle in the semilinear group.

**Definition 1.1 (Normality of the PSL image).**

$$\operatorname{Normal}(\operatorname{pslImage})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_normal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The embedded determinant-one projective classes form a normal subgroup of the semilinear group.

**Definition 1.2 (Simplicity of the PSL image).**

$$\operatorname{IsSimpleGroup}(\operatorname{pslImage})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_simple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The embedding identifies this image with the simple degree-three projective special linear group.

**Theorem 1.3 (Faithfulness on the PSL image).**

$$\operatorname{Injective}(\operatorname{conjNormal}(\operatorname{pslImage}))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_conj_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation of the semilinear group on the PSL image is injective.

**Theorem 1.4 (The sandwich between PSL and its automorphism group).**

$$\operatorname{AlmostSimpleWithPSL}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.almostSimpleWithPSL` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The injective ambient conjugation action restricts on the simple noncommutative PSL image to inner conjugation.

**Theorem 1.5 (The socle).**

$$\operatorname{IsLeast}(\{\operatorname{S}:\operatorname{Subgroup}\operatorname{Candidate}|\operatorname{Normal}(\operatorname{S})\land\operatorname{S}\neq\perp\},\operatorname{pslImage})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_isLeast_nontrivial_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The PSL image is the least nontrivial normal subgroup. A nontrivial normal subgroup disjoint from it would centralize it, which contradicts faithfulness.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.almostSimpleWithPSL`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_conj_injective`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_isLeast_nontrivial_normal`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_normal`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple.pslImage_simple`
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate](CaminaCandidate.md)
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaPSLSimplicity](CaminaPSLSimplicity.md)
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaSemilinear](CaminaSemilinear.md)
