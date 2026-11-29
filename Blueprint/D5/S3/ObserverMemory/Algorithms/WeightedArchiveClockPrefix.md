# Weighted Clock Estimation Through a Fixed Length

## Abstract

A bound on the spread of compatible clocks characterizes estimation through a given length.

**Definition 1.1 (A decoder through a given length).**

$$\forall X, A, Y : Type, \forall S : \operatorname{System}\left(X, A, Y\right), \forall s : \operatorname{List}\left(X\right), \forall h : \mathbb{N}, \forall r : \mathbb{N}, \operatorname{HasVisibleArchiveDecoderThrough}\left(S, s, h, r\right) \iff (\exists f : \operatorname{List}\left(\operatorname{Prod}\left(A, Y\right)\right) \to \mathbb{Z}, \forall x : X, (x \in s) \Rightarrow (\forall w : \operatorname{List}\left(A\right), (\operatorname{Legal}\left(S, x, w\right)) \Rightarrow ((\operatorname{length}\left(w\right) \leq h) \Rightarrow ((\operatorname{clock}\left(S, x, w\right) \leq f\left(\operatorname{visibleArchive}\left(S, x, w\right)\right) + r) \land (f\left(\operatorname{visibleArchive}\left(S, x, w\right)\right) \leq \operatorname{clock}\left(S, x, w\right) + r)))))$$

*Formalization.* `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix.HasVisibleArchiveDecoderThrough` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A decoder gives one integer estimate for each visible archive. Its error is at most the radius on every legal execution from an allowed start through the given length.

**Theorem 1.2 (A spread bound characterizes a decoder).**

$$\forall X, A, Y : Type, \forall S : \operatorname{System}\left(X, A, Y\right), \forall s : \operatorname{List}\left(X\right), \forall h : \mathbb{N}, \forall r : \mathbb{N}, \operatorname{HasVisibleArchiveDecoderThrough}\left(S, s, h, r\right) \iff (\forall x : X, (x \in s) \Rightarrow (\forall y : X, (y \in s) \Rightarrow (\forall u : \operatorname{List}\left(A\right), \forall v : \operatorname{List}\left(A\right), (\operatorname{length}\left(u\right) \leq h) \Rightarrow ((\operatorname{length}\left(v\right) \leq h) \Rightarrow ((\operatorname{Legal}\left(S, x, u\right)) \Rightarrow ((\operatorname{Legal}\left(S, y, v\right)) \Rightarrow ((\operatorname{visibleArchive}\left(S, x, u\right) = \operatorname{visibleArchive}\left(S, y, v\right)) \Rightarrow (\operatorname{clock}\left(S, x, u\right) - \operatorname{clock}\left(S, y, v\right) \leq r + r))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix.has_visible_archive_decoder_through_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two legal executions from allowed starts, each within the length bound. If their archives agree, their signed clock difference is at most twice the radius. Both orders of the two executions occur in the quantifier.

For an archive that occurs, one compatible clock minus twice the radius bounds all compatible clocks from below. The least compatible integer clock therefore exists. Adding the radius gives an estimate within the radius of every compatible clock.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix.HasVisibleArchiveDecoderThrough`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix.has_visible_archive_decoder_through_iff`
- Dependency: [D5/S3/ObserverMemory/Algorithms/ArchiveClockRecovery](ArchiveClockRecovery.md)
