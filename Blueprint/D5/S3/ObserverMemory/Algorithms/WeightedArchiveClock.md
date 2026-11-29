# Weighted Archive Clocks

## Abstract

A finite certificate determines whether a visible archive estimates every compatible weighted clock within a given radius.

**Definition 1.1 (Uniform error from a visible archive).**

$$\forall X, A, Y : Type, \forall S : \operatorname{System}\left(X, A, Y\right), \forall s : \operatorname{List}\left(X\right), \forall r : \mathbb{N}, (\operatorname{HasVisibleArchiveDecoder}\left(S, s, r\right)) \iff (\exists f : \operatorname{List}\left(\operatorname{Prod}\left(A, Y\right)\right) \to \mathbb{Z}, \forall x : X, (x \in s) \Rightarrow (\forall w : \operatorname{List}\left(A\right), (\operatorname{Legal}\left(S, x, w\right)) \Rightarrow ((\operatorname{clock}\left(S, x, w\right) \leq f\left(\operatorname{visibleArchive}\left(S, x, w\right)\right) + r) \land (f\left(\operatorname{visibleArchive}\left(S, x, w\right)\right) \leq \operatorname{clock}\left(S, x, w\right) + r))))$$

*Formalization.* `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.HasVisibleArchiveDecoder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One integer-valued decoder receives the visible archive. On every legal word from an allowed start, its estimate and the clock differ by at most the radius.

**Definition 1.2 (Closed returns and short differences).**

$$\forall X, A, Y : Type, \forall S : \operatorname{System}\left(X, A, Y\right), \forall s : \operatorname{List}\left(X\right), \forall k : \mathbb{N}, \forall d : \mathbb{N}, (\operatorname{VisibleRadiusCertificate}\left(S, s, k, d\right)) \iff (\forall x : X, (x \in s) \Rightarrow (\forall y : X, (y \in s) \Rightarrow ((\forall p : \operatorname{List}\left(A\right), (\operatorname{SynchronizedPath}\left(S, x, y, p\right)) \Rightarrow (\forall u : \operatorname{List}\left(A\right), ((\operatorname{SynchronizedPath}\left(S, \operatorname{stateAfter}\left(S, x, p\right), \operatorname{stateAfter}\left(S, y, p\right), u\right)) \land ((\operatorname{stateAfter}\left(S, \operatorname{stateAfter}\left(S, x, p\right), u\right) = \operatorname{stateAfter}\left(S, x, p\right)) \land (\operatorname{stateAfter}\left(S, \operatorname{stateAfter}\left(S, y, p\right), u\right) = \operatorname{stateAfter}\left(S, y, p\right)))) \Rightarrow (\operatorname{clock}\left(S, \operatorname{stateAfter}\left(S, x, p\right), u\right) = \operatorname{clock}\left(S, \operatorname{stateAfter}\left(S, y, p\right), u\right)))) \land (\forall w : \operatorname{List}\left(A\right), ((\operatorname{length}\left(w\right) \leq k) \land (\operatorname{SynchronizedPath}\left(S, x, y, w\right))) \Rightarrow ((\operatorname{clock}\left(S, x, w\right) - \operatorname{clock}\left(S, y, w\right) \leq d) \land (\operatorname{clock}\left(S, y, w\right) - \operatorname{clock}\left(S, x, w\right) \leq d))))))$$

*Formalization.* `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.VisibleRadiusCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

From two allowed initial states, follow any synchronized prefix. A synchronized return to the resulting ordered pair must have equal clocks. Every synchronized word through the given length bound must have a clock difference within the spread in both directions.

**Theorem 1.3 (Finite criterion for uniform weighted clock estimation).**

$$\forall X, A, Y : Type, \forall S : \operatorname{System}\left(X, A, Y\right), \forall s : \operatorname{List}\left(X\right), \forall t : \operatorname{List}\left(X\right), \forall r : \mathbb{N}, (\forall x : X, x \in t) \Rightarrow ((\operatorname{HasVisibleArchiveDecoder}\left(S, s, r\right)) \iff (\operatorname{VisibleRadiusCertificate}\left(S, s, \operatorname{length}\left(t\right) \times \operatorname{pred}\left(\operatorname{length}\left(t\right)\right), r + r\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.visible_weighted_archive_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the state list cover the state type and let its length be n. A uniform integer radius r exists exactly when every reachable closed synchronized return has equal clocks and all synchronized words of length at most n times its predecessor have absolute clock difference at most 2r.

A shortest synchronized word realizing a given clock difference visits distinct ordered pairs before its two runs meet. Repeated ordered pairs factor a synchronized archive into a prefix and a closed return. A nonzero return can be repeated. Once both runs reach the same state, their remaining costs agree. The finite criterion reduces the remaining gap bounds to short archives.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.HasVisibleArchiveDecoder`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.VisibleRadiusCertificate`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.visible_weighted_archive_radius_iff`
- Dependency: [D5/S3/ObserverMemory/Algorithms/ArchiveClockRecovery](ArchiveClockRecovery.md)
