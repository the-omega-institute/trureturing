# The signed quaternion connection element

## Abstract

The central quotient of three quaternion groups has 27 generating oriented connections and an involution z.

**Theorem 1.1 (The signed square).**

$$s^{2}=54([z]-1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing.quaternion_skew_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

In ℤ[Q], s is the sum of [c] − [c⁻¹] over the 27 images c of the positive axis triples, [z] is the basis element for the common central negative unit, and 1 is the group-ring unit.

The four even central sign triples form the quotient kernel. Write p for the sum of the three positive axes in one quaternion group and n for its negative unit. Then (1−n)p² = −3(1−n). The three coordinate images commute and identify their negative units with z. The signed sum of the positive axis triples and their negative inverse terms is (1−[z]) times the product of the three copies of p. Squaring and using (1−[z])² = 2(1−[z]) gives the displayed identity.

The positive connection map is injective. An inverse collision forces all three axes to agree and would make z trivial. Coordinatewise ratios of connections with two common axes generate the three factor images. The first factor embeds and supplies the two noncommuting quaternion axes. The quotient has order 8³/4 = 128.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing.quaternion_skew_square`
