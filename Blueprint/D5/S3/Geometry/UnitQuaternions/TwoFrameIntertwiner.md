# Tracking a half-turn ambiguity through two frames

## Abstract

When can two configurations in the same half-turn fiber still agree after a native gate word?

Let J be the half-turn about the i axis. The single-frame model reports the unordered fiber {X,JXJ}. This represents a signed four-reading instrument when its equal-output fibers have that form, as in the source. A bilateral word sends X to AXB⁻¹. Here A and B act on real three-vectors by chronological conjugations with the native Hurwitz half-units. The formal observation is equality of the indicated candidate sets. It includes rotations as permutations of the axis space. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7327103405

Put U=A⁻¹JAJ and V=B⁻¹JBJ. For distinct X and Y, let E mean that the two candidate sets agree at both times. Let M mean Y=JXJ. If Y=X the two measurements always agree. A word returns on one side when it carries the unoriented i axis back to itself.

**Theorem 1.1 (A surviving distinct partner intertwines the transported half-turns).**

$$E \iff M \land UX = XV$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner.native_ambiguity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of first fibers gives Y=X or Y=JXJ. In the latter case the second candidate comparison reduces, by group cancellation, to UX=XV. A native word has U=1 precisely when its cyclic axis shift returns i. Thus two returns preserve the old fibers globally. If exactly one side returns, one intertwining factor is the identity and the other is nonidentity; cancellation makes a distinct partner impossible. With both axes moved the displayed equation gives the remaining locus.

For length n let m denote the number of left address words that return. Keep the order within each register. Let H=8ⁿ and let k(true)=m and k(false)=H−m. A choice of two return flags p,q prescribes a set of word pairs counted by K(p,q).

**Theorem 1.2 (Return counts of arbitrary-length native words).**

$$3m = H + 2(-4)^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner.native_word_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each native conjugation permutes the squared coordinates by a cyclic shift of +1 or −1. Four sign addresses produce each shift. The accumulated shift of a word is its sum modulo three. For the counts at the three residues the next count at j is four times the sum at j−1 and j−2. The constant mode has multiplier 8 and the two centered modes have multiplier −4. This gives the displayed return formula and K(p,q)=k(p)k(q) for all four flag choices. At length two the 64 one-sided words include 32 returns. The 4096 pairs split into 1024 double returns, 2048 mixed returns and 1024 double moves.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner.native_ambiguity`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/TwoFrameIntertwiner.native_word_counts`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance](HurwitzAxisCovariance.md)
