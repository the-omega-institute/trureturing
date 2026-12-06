# Refutation of the almost simple full-index conjecture

## Abstract

The counterexample to the almost simple full-index conjecture.

**Definition 1.1 (Almost simple groups).**

$$\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}],\operatorname{IsAlmostSimple}(\operatorname{G})\iff(\exists(\operatorname{S}:\operatorname{Type})(\operatorname{g}:\operatorname{Group}\operatorname{S}),\operatorname{IsSimpleGroup}(\operatorname{S})\land\neg\operatorname{IsMulCommutative}(\operatorname{S})\land(\exists\operatorname{f}:(\operatorname{MonoidHom}(\operatorname{G},\operatorname{Aut}(\operatorname{S}))),\operatorname{Injective}(\operatorname{f})\land\operatorname{Inn}(\operatorname{S})\le\operatorname{range}(\operatorname{f})))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.IsAlmostSimple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The group G embeds into the automorphism group of a noncommutative simple group S with image containing every inner automorphism of S.

**Definition 1.2 (Conjecture 1).**

$$\operatorname{claim}=(\forall(\operatorname{G}:\operatorname{Type})[\operatorname{Group}\operatorname{G}][\operatorname{Finite}\operatorname{G}],\operatorname{IsAlmostSimple}(\operatorname{G})\implies(\operatorname{FullIndex}(\operatorname{G})\lor(\neg\operatorname{IsSimpleGroup}(\operatorname{G})\land\operatorname{QuasiCentralPrime}(\operatorname{G},2)\land(\forall\operatorname{p}:\mathbb{N},\operatorname{QuasiCentralPrime}(\operatorname{G},\operatorname{p})\implies\operatorname{p}=2))))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.claim` (`✓ std3`).

*Citation.* Camina, Alan R.; Camina, Rachel D.; Lewis, Mark L.; Gilabert, Iris; Saunders, Jack (2026). *Groups of full index revisited*. DOI: [10.48550/arXiv.2612.02896](https://doi.org/10.48550/arXiv.2612.02896). URL: <https://arxiv.org/abs/2612.02896v1>.

*Commentary.*

Suppose that G is a finite almost simple group. Then either G is full index or G is not simple and 2 is the only quasi-central prime for G.

**Theorem 1.3 (Almost simplicity of the witness).**

$$\operatorname{IsAlmostSimple}(\operatorname{Candidate})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_isAlmostSimple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation on the embedded PSL is faithful and contains every inner automorphism of that subgroup.

**Theorem 1.4 (Trivial centre).**

$$\operatorname{center}(\operatorname{Candidate})=\perp$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_center_eq_bot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A central element acts trivially by conjugation on the PSL image. Faithfulness forces that element to be the identity.

**Theorem 1.5 (Nonsimplicity).**

$$\neg\operatorname{IsSimpleGroup}(\operatorname{Candidate})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_not_simple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The PSL image is a nontrivial normal subgroup contained in the kernel of the projection onto the order-three field factor.

**Theorem 1.6 (The counterexample and its invariants).**

$$\operatorname{Finite}(\operatorname{Candidate})\land\operatorname{IsAlmostSimple}(\operatorname{Candidate})\land\neg(\operatorname{FullIndex}(\operatorname{Candidate})\lor(\neg\operatorname{IsSimpleGroup}(\operatorname{Candidate})\land\operatorname{QuasiCentralPrime}(\operatorname{Candidate},2)\land(\forall\operatorname{p}:\mathbb{N},\operatorname{QuasiCentralPrime}(\operatorname{Candidate},\operatorname{p})\implies\operatorname{p}=2)))\land\operatorname{center}(\operatorname{Candidate})=\perp\land\neg\operatorname{IsSimpleGroup}(\operatorname{Candidate})\land\operatorname{IsLeast}(\{\operatorname{S}:\operatorname{Subgroup}\operatorname{Candidate}|\operatorname{Normal}(\operatorname{S})\land\operatorname{S}\neq\perp\},\operatorname{pslImage})\land\operatorname{card}(\operatorname{Candidate})=844215551262720\land\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{inl}(\operatorname{jordanProjective})))=12288\land\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{singer}))=4161\land(\forall\operatorname{x}:\operatorname{Candidate},3\mid\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{x})))\land\operatorname{centralizerGcd}(\operatorname{Candidate})=3\land\operatorname{classSizeLcm}(\operatorname{Candidate})=\operatorname{card}(\operatorname{Candidate})/3\land\operatorname{classSizeLcm}(\operatorname{Candidate})=281405183754240\land(\forall\operatorname{p}:\mathbb{N},\operatorname{QuasiCentralPrime}(\operatorname{Candidate},\operatorname{p})\iff\operatorname{p}=3)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an irreducible characteristic cubic in the projective base group, 4161 divides the projective centralizer order. Since 3 divides 4161, this gives the required divisibility by 3 in that case.

The finite almost simple semilinear group is centre-free and nonsimple, with socle pslImage. Its order is 844215551262720, its Jordan and Singer centralizers have orders 12288 and 4161, and 3 divides every centralizer order. The centralizer gcd is 3 and the class size lcm is the group order divided by 3, namely 281405183754240. Thus full index fails. The only quasi-central prime is 3, so the second alternative fails as well.

**Theorem 1.7 (Refutation of Conjecture 1).**

$$\neg\operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result` (`✓ std3`). ∎

*Resolves.* `Problems/camina-et-al-2026-full-index-conjecture-1` (refuted) by `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"camina-et-al-2026-full-index-conjecture-1","declaration_gid":"D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

Apply the conjecture to the finite almost simple group formed by PGL of degree 3 over the field of order 64 and the entrywise fourth Frobenius. Its class size lcm differs from its order, and its unique quasi-central prime is 3.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.IsAlmostSimple`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_center_eq_bot`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_counterexample`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_isAlmostSimple`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.candidate_not_simple`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.claim`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result`
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple](CaminaAlmostSimple.md)
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaIrreducibleCubic](CaminaIrreducibleCubic.md)
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaSplitSpectrum](CaminaSplitSpectrum.md)
