# The records of the ring cell with three axes

## Abstract

For three axes every class of states with the same record under a constant flux is a single state or a pair. The number of different records is 4033, 4066, 4087 or 4096 when the flux has zero, one, two or three bits equal to 1.

**Definition 1.1 (The four numbers).**

$$\begin{gathered}\operatorname{recordCount}(0) = 4033, \quad \operatorname{recordCount}(1) = 4066, \quad \operatorname{recordCount}(2) = 4087,\\{} \forall j \in \mathbb{N}, 3 \le j \implies \operatorname{recordCount}(j) = 4096\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.recordCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The argument is the number of axes on which the constant flux has the bit 1. The values above 3 are never used.

**Theorem 1.2 (Records of the cell with twelve bits).**

$$\begin{gathered}\forall E \in \operatorname{Bits}(3),\\{} (\forall s \in \operatorname{State}(3), \lvert \{s' \in \operatorname{State}(3) \mid \operatorname{SameRecord}_{E}(s, s')\} \rvert = 1 \lor \lvert \{s' \in \operatorname{State}(3) \mid \operatorname{SameRecord}_{E}(s, s')\} \rvert = 2) \land\\{} \lvert \operatorname{ControlledCompletion}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output}) \rvert = \operatorname{recordCount}(\lvert \{k \in \mathbb{Z}/3 \mid E(k) = 1\} \rvert)\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.threeAxis_records` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

The cell with three axes has 4096 states. Under a constant flux E a state shares its public record with at most one other state. The number of different records, which is the number of states of the smallest machine with these records, depends only on the number of bits 1 of E: it is 4033, 4066, 4087 and 4096 for zero, one, two and three such bits. So 63, 30, 9 and 0 pairs of states cannot be separated.

Any two axes of a ring with three axes are adjacent, so at most one axis is ambiguous and a class has at most two states. By the theorem on classes the number of records is the number of states that carry the code 2 on each of their ambiguous axes. This number is obtained by a finite computation over all 4096 states, for each of the eight fluxes: sixteen ticks decide whether an axis is ambiguous.

That the count depends only on the number of bits 1 reflects the rotations of the ring, which permute the axes of the flux: all words of length three with the same number of bits 1 are rotations of each other.

**Definition 1.3 (The assertion that the number of records is a power of two).**

$$\operatorname{claim} \iff (\forall E \in \operatorname{Bits}(3), \exists k \in \mathbb{N}, \lvert \operatorname{ControlledCompletion}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output}) \rvert = 2^{k})$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the public record under a constant flux were determined by explicit linear maps of the twelve bits of the state, then the states with equal records would be the cosets of a subspace, and the number of records would be a power of two.

**Theorem 1.4 (The number of records is not a power of two).**

$$\neg (\forall E \in \operatorname{Bits}(3), \exists k \in \mathbb{N}, \lvert \operatorname{ControlledCompletion}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output}) \rvert = 2^{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the flux 000 the number of records is 4033, which is an odd number larger than 1. So the partition of the states into classes with equal records is not a partition into the cosets of a subspace. Its classes have the sizes one and two.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.claim`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.recordCount`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.result`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.threeAxis_records`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/ConstantFlux](ConstantFlux.md)
