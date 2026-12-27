# A universal host for minimum insertion degrees

## Abstract

One regular host realizes every positive insertion-degree spectrum containing one.

Write a for true and b for false. Vary the lengths of unary source words while keeping the host language fixed. The spectrum records the first stage at which each output can appear, over all ways to obtain it.

**Definition 1.1 (An adjacent pair).**

$$\forall w \in List\left(Bool\right),\; adjacent\left(w\right) \Leftrightarrow \left(\exists x \in List\left(Bool\right),\; \exists y \in List\left(Bool\right),\; w = append\left(x, cons\left(true, cons\left(true, y\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Words/UniversalInsertionSpectrum.adjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two copies of a must occur consecutively. Both surrounding words may be empty.

**Definition 1.2 (The fixed host language).**

$$\forall w \in List\left(Bool\right),\; w \in host \Leftrightarrow \left(\left(\neg true \in w\right) \lor adjacent\left(w\right)\right)$$

*Formalization.* `D5/S1/Words/UniversalInsertionSpectrum.host` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Accept a word if it has no a or has a pair of consecutive copies of a. A four-state automaton remembers whether it has seen no a, just read an isolated a, left an isolated a behind, or already seen a pair.

**Definition 1.3 (A unary source).**

$$\forall S \in Set\left(\mathbb{N}\right),\; \forall w \in List\left(Bool\right),\; w \in source\left(S\right) \Leftrightarrow \left(\exists n \in \mathbb{N},\; n \in S \land w = replicate\left(n, true\right)\right)$$

*Formalization.* `D5/S1/Words/UniversalInsertionSpectrum.source` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take one word consisting of n copies of a for every prescribed length n. The set of lengths can be infinite.

**Definition 1.4 (Minimum positive degrees).**

$$\forall A \in Set\left(List\left(Bool\right)\right),\; \forall B \in Set\left(List\left(Bool\right)\right),\; \forall k \in \mathbb{N},\; k \in degrees\left(A, B\right) \Leftrightarrow \left(0 < k \land \left(\exists w \in List\left(Bool\right),\; w \in fixedDegreeInsertion\left(k, A, B\right) \land \left(\forall j \in \mathbb{N},\; 0 < j \Rightarrow \left(w \in fixedDegreeInsertion\left(j, A, B\right) \Rightarrow k \le j\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Words/UniversalInsertionSpectrum.degrees` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In stage k the source is split into k factors and the host into k+1. They alternate starting with the host. Empty factors are permitted. A word contributes only its smallest positive stage.

**Theorem 1.5 (Every positive spectrum containing one occurs).**

$$IsRegular\left(host\right) \land \left(\forall S \in Set\left(\mathbb{N}\right),\; 1 \in S \Rightarrow \left((\forall n \in \mathbb{N},\; n \in S \Rightarrow 0 < n) \Rightarrow degrees\left(source\left(S\right), host\right) = S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/UniversalInsertionSpectrum.universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An output without an adjacent pair must have come from a pure b host. Inserting only copies of a cannot destroy an existing pair. Each source piece contributes at most one a, and inserting every a separately attains this bound. Thus n repetitions of ba have minimum degree n whenever n is prescribed.

For an output containing a pair and at least one other a, remove an a outside the pair. What remains belongs to the host, and the removed letter is available because one is prescribed. With exactly two copies of a the host could not have supplied a pair as the source is nonempty. The length two source is therefore available, and the pair can be inserted together.

## References

- Truth anchor: `D5/S1/Words/UniversalInsertionSpectrum.adjacent`
- Truth anchor: `D5/S1/Words/UniversalInsertionSpectrum.degrees`
- Truth anchor: `D5/S1/Words/UniversalInsertionSpectrum.host`
- Truth anchor: `D5/S1/Words/UniversalInsertionSpectrum.source`
- Truth anchor: `D5/S1/Words/UniversalInsertionSpectrum.universal`
- Dependency: [D5/S1/Words/IterationDepthNoGap](IterationDepthNoGap.md)
