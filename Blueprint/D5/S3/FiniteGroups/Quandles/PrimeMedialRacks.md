# Vojtěchovský–Yang Conjecture 6.5

## Abstract

The exceptional prime-order medial rack classes are precisely the affine quandle classes with multiplier a ≠ 0,1.

**Definition 1.1 (The 2-reductive identity).**

$$\forall R \in Type,\; [\operatorname{Rack}\left(R\right)], \operatorname{TwoReductive}\left(R\right) \iff (\forall x \in R,\; \forall y \in R,\; \forall u \in R,\; \forall v \in R,\; (x * u) * v = (y * u) * v)$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.TwoReductive` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The operation is the given left rack operation. The identity compares two iterated left translations.

**Definition 1.2 (The affine operation).**

$$\forall p \in \mathbb{N},\; \forall a \in \operatorname{ZMod}\left(p\right),\; \forall x \in \operatorname{ZMod}\left(p\right),\; \forall y \in \operatorname{ZMod}\left(p\right),\; \operatorname{affine}\left(a, x, y\right) = (1 - a) x + a y$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.affine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The argument a is the multiplier of the second operand.

**Definition 1.3 (Rack isomorphism classes).**

$$\forall n \in \mathbb{N},\; \operatorname{RackClass}\left(n\right) = \operatorname{RackTables}\left(\operatorname{Fin}\left(n\right)\right) / \sim$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.RackClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The rack operation tables have bijective rows and satisfy left self-distributivity. The quotient relation identifies tables exactly when a bijection of the carrier preserves the operation.

**Definition 1.4 (Medial rack classes).**

$$\forall n \in \mathbb{N},\; r_{\mathrm{med}}\left(n\right) = \lvert \{c : \operatorname{RackClass}\left(n\right) \mid \operatorname{Medial}\left(c\right)\} \rvert$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.medialRackCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The defining law descends to rack isomorphism classes.

**Definition 1.5 (2-reductive rack classes).**

$$\forall n \in \mathbb{N},\; r_{\mathrm{red}}\left(n\right) = \lvert \{c : \operatorname{RackClass}\left(n\right) \mid \operatorname{TwoReductive}\left(c\right)\} \rvert$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.reductiveRackCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The defining law descends to rack isomorphism classes.

**Definition 1.6 (Medial quandle classes).**

$$\forall n \in \mathbb{N},\; q_{\mathrm{med}}\left(n\right) = \lvert \{c : \operatorname{RackClass}\left(n\right) \mid \operatorname{Medial}\left(c\right) \land \operatorname{Idempotent}\left(c\right)\} \rvert$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.medialQuandleCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The defining law and idempotence both descend to rack isomorphism classes.

**Definition 1.7 (2-reductive quandle classes).**

$$\forall n \in \mathbb{N},\; q_{\mathrm{red}}\left(n\right) = \lvert \{c : \operatorname{RackClass}\left(n\right) \mid \operatorname{TwoReductive}\left(c\right) \land \operatorname{Idempotent}\left(c\right)\} \rvert$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.reductiveQuandleCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The defining law and idempotence both descend to rack isomorphism classes.

**Theorem 1.8 (The two class-count differences and idempotence).**

$$\forall p \in \mathbb{N},\; \operatorname{Prime}\left(p\right) \to (r_{\mathrm{med}}\left(p\right) - r_{\mathrm{red}}\left(p\right) = p - 2) \land (q_{\mathrm{med}}\left(p\right) - q_{\mathrm{red}}\left(p\right) = p - 2) \land (\forall R \in Type,\; [\operatorname{Rack}\left(R\right)], \lvert R \rvert = p \to \operatorname{Medial}\left(R\right) \to \neg \operatorname{TwoReductive}\left(R\right) \to \forall x \in R,\; x * x = x)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result` (`✓ std3`). ∎

*Resolves.* `Problems/vojtechovsky-yang-conjecture-6-5` (proved) by `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"vojtechovsky-yang-conjecture-6-5","declaration_gid":"D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Petr Vojtěchovský and Seung Yeop Yang (2019). *Enumeration of racks and quandles up to isomorphism*. DOI: [10.1090/mcom/3409](https://doi.org/10.1090/mcom/3409). URL: <https://arxiv.org/abs/1911.04991v1>.

*Commentary.*

The displacement group D is generated by the products of one left translation with the inverse of another. Mediality makes D abelian. Each point stabilizer lies in the centralizer in D of any fixed left translation. Its index therefore divides each displacement orbit size and their sum p. Index one forces 2-reductivity. Index p gives one orbit, and the abelian permutation action is then regular.

In the regular case the centralizer is trivial. Two points with the same left translation must coincide, which gives idempotence by self-distributivity. Cyclic coordinates turn the displacement action into translations and conjugation by the left translation at zero into multiplication by a. The operation is (1 − a)x + ay, with a distinct from zero and one.

Comparing the left translations at a point and at zero shows that an isomorphism between affine models is additive after subtracting its value at zero. Such a map is multiplication by a nonzero scalar over the prime field. Preservation of the product of zero and one then forces the multipliers to agree. Both differences count these exceptional classes. At p = 2 there are no eligible multipliers.

Etingof, Guralnick and Soloviev classify connected racks of prime size. Hulpke, Stanovský and Vojtěchovský count the connected affine quandles. Bonatto classifies connected medial racks. The orbit index argument establishes which medial racks enter the connected affine case. The medial quandle argument also relates to the affine meshes of Jedlička, Pilitowska, Stanovský and Zamojska-Dzienio.

## References

- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.RackClass`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.TwoReductive`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.affine`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.medialQuandleCount`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.medialRackCount`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.reductiveQuandleCount`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.reductiveRackCount`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/PrimeMedialRacks.result`
