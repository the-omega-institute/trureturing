# Power-map divisibility for finite groups

## Abstract

Frobenius divisibility extends to every subset invariant under conjugation by a subgroup.

**Theorem 1.1 (Frobenius’s full-group invariant-set theorem).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], \forall S \in \operatorname{Set}\left(G\right),\; \forall n \in \mathbb{N},\; \left(\forall a \in G,\; \forall y \in G,\; y \in S \Rightarrow a \cdot y \cdot a^{-1} \in S\right) \Rightarrow \gcd\left(n, \lvert G \rvert\right) \mid \lvert \{ x: G \mid x^{n} \in S \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.normal_subset_all` (`✓ std3`). ∎

*Citation.* Georg Frobenius (1903). *Über einen Fundamentalsatz der Gruppentheorie*. DOI: [10.3931/e-rara-18876](https://doi.org/10.3931/e-rara-18876).

*Commentary.*

Theorem IV in §2 treats the full conjugation action. The proof uses the prime-power case and coprime composition via preimages. For exponent zero the preimage is the whole group when the identity belongs to S and empty otherwise.

**Theorem 1.2 (Frobenius’s centralizer root-count theorem).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], \forall l \in G,\; \forall n \in \mathbb{N},\; \gcd\left(n, \lvert \operatorname{centralizer}\left(G, l\right) \rvert\right) \mid \lvert \{ x: G \mid x^{n} = l \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.frobenius_root_count` (`✓ std3`). ∎

*Citation.* Georg Frobenius (1903). *Über einen Fundamentalsatz der Gruppentheorie*. DOI: [10.3931/e-rara-18876](https://doi.org/10.3931/e-rara-18876).

*Commentary.*

Theorem II in §1 gives the centralizer gcd. Every root lies in the centralizer of l, in which l is central. Use the full-group invariant-set theorem on that central singleton. The Lean statement includes exponent zero.

**Theorem 1.3 (Targets invariant under conjugation by a subgroup).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], \forall H \in \operatorname{Subgroup}\left(G\right),\; \forall S \in \operatorname{Set}\left(G\right),\; \forall n \in \mathbb{N},\; \left(\forall a \in H,\; \forall y \in G,\; y \in S \Rightarrow a \cdot y \cdot a^{-1} \in S\right) \Rightarrow \gcd\left(n, \lvert H \rvert\right) \mid \lvert \{ x: G \mid x^{n} \in S \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.invariant_subset_divisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Georg Frobenius (1903). *Über einen Fundamentalsatz der Gruppentheorie*. DOI: [10.3931/e-rara-18876](https://doi.org/10.3931/e-rara-18876).

*Commentary.*

Partition S into H-orbits. Root counts agree along an orbit by conjugation. Its stabilizer embeds in the ambient centralizer. By orbit–stabilizer and Frobenius, the orbit size times its common root count is a multiple of the required gcd. This also covers an empty S.

**Theorem 1.4 (Lazorec’s normalizer divisor).**

$$\forall G \in Type*,\; [\operatorname{Group}\left(G\right)], [\operatorname{Finite}\left(G\right)], \forall L \in \operatorname{Subgroup}\left(G\right),\; \forall n \in \mathbb{N},\; \gcd\left(n, \lvert \operatorname{normalizer}\left(G, L\right) \rvert\right) \mid \lvert \{ x: G \mid x^{n} \in L \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.lazorec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mihai-Silviu Lazorec (2026). *A set theoretic version of equations on groups*. DOI: [10.1007/s13366-026-00844-y](https://doi.org/10.1007/s13366-026-00844-y). URL: <https://arxiv.org/abs/2603.27026v1>.

*Commentary.*

The normalizer of L in the ambient group preserves L. The ambient power preimage is the disjoint union of the fibers over the elements of L, so its cardinality is exactly the sum in the first open problem in §2 after Lemma 2.1. The question assumes positive n and nonnormal L. This statement quantifies over every natural exponent and every subgroup, including normal subgroups.

## References

- Truth anchor: `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.frobenius_root_count`
- Truth anchor: `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.invariant_subset_divisibility`
- Truth anchor: `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.lazorec`
- Truth anchor: `D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility.normal_subset_all`
