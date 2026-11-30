# Ta’s two order-81 free-quandle quotients

## Abstract

The two named order-81 quandles in Ta Remark 6.3 are quotients of every free commutative quandle of finite rank at least four.

**Definition 1.1 (The first coordinate carrier).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C1`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C1` (`✓ std3`).

*Citation.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

C1 is the product of four copies of ZMod 3.

**Definition 1.2 (The third coordinate carrier).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C3`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C3` (`✓ std3`).

*Citation.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

C3 is the product ZMod 3 × ZMod 3 × ZMod 9.

**Definition 1.3 (The D(1) operation).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op1`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op1` (`✓ std3`).

*Citation.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

On C1, form the loop product by adding the coordinates and adding (x₂y₃ − x₃y₂)(x₄ − y₄) to the first coordinate. The operation op1(x,y) is the loop product of −x and −y.

**Definition 1.4 (The D(3) operation).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op3`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op3` (`✓ std3`).

*Citation.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

On C3, form the loop product by adding the coordinates and adding 3(x₁y₂ − x₂y₁)(x₃ − y₃) to the third coordinate, using the residue representatives for the first two coordinates. The operation op3(x,y) is the loop product of 5x and 5y.

**Definition 1.5 (Mediality).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.medial`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.medial` (`✓ std3`).

*Citation.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

An operation is medial when (x*y)*(z*t)=(x*z)*(y*t) for all four inputs.

**Definition 1.6 (The first quandle structure).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle1`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

The Quandle instance on C1 uses op1 as its action. Its explicit inverse translations solve the three additive coordinates and then the central coordinate.

**Definition 1.7 (The third quandle structure).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle3`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle3` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

The Quandle instance on C3 uses op3 as its action. Reducing the third coordinate modulo three determines the correction in each inverse translation.

**Definition 1.8 (The supplied commutativity relations).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.commRelation`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.commRelation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

The presentation adds act(a,b)=act(b,a) for every pair of quandle terms.

**Definition 1.9 (The free commutative quandle).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.Free`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.Free` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

Free X is the existing presented-quandle quotient on generators X with commRelation.

**Definition 1.10 (The generator map).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.generator`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.generator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

The generator map sends each x in X to the corresponding generator term class.

**Definition 1.11 (The universal property).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.IsFreeCommutative`

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.IsFreeCommutative` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

The operation on F is commutative. Every assignment of X to any commutative quandle extends to a unique action-preserving homomorphism from F.

**Theorem 1.12 (Both quotient maps exist).**

Lean statement: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.result`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.result` (`✓ std3`). ∎

*Resolves.* `Problems/ta-2026-remark-6-3-free-quandle-quotients` (proved) by `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ta-2026-remark-6-3-free-quandle-quotients","declaration_gid":"D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *On medial Latin quandles and affine modules*. DOI: [10.48550/arXiv.2602.08875](https://doi.org/10.48550/arXiv.2602.08875). URL: <https://arxiv.org/abs/2602.08875v2>.

*Commentary.*

For every finite type X of cardinality at least four, Free X with its generator map is free among commutative quandles. Both named target operations are nonmedial. There is a surjective quandle homomorphism from Free X to C1 and a surjective quandle homomorphism from Free X to C3. In D(1), zero and the second, third and fourth basis vectors generate the entire carrier. In D(3), zero and the three coordinate basis vectors generate the entire carrier. In each model, the action at zero recovers the loop product, and repetitions of axis generators give the desired coordinates. An associator supplies the first coordinate generator of D(1). The presentation lift maps any four selected free generators to the selected values.

## References

- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C1`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.C3`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.Free`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.IsFreeCommutative`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.commRelation`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.generator`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.medial`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op1`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.op3`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle1`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.quandle3`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients.result`
- Dependency: [D5/S0/Certificates/Quandles/PresentedQuandle](../../../S0/Certificates/Quandles/PresentedQuandle.md)
