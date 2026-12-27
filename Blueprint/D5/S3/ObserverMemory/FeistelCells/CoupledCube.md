# A coupled cube with a hidden byte

## Abstract

Eight ring cells with three axes sit on the vertices of a cube, and each cell receives its flux from the public words of its three neighbours. There are 256 states of the cube that differ in the private words of all cells and have the same public record of all eight cells for ever.

**Definition 1.1 (States of the cube).**

$$\operatorname{Cube} = (\operatorname{Fin}(8) \to \operatorname{State}(3))$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.Cube` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertices of a cube are numbered from 0 to 7 by three bits. A state of the cube puts one state of the ring cell with three axes on every vertex, which makes 96 bits.

**Definition 1.2 (The coupling of three public words).**

$$\forall x, y, z \in \operatorname{Bits}(3), \operatorname{coupling}(x, y, z) = (x_{1}, x_{0}, x_{2}) + (y_{0}, y_{2}, y_{1}) + (z_{2}, z_{0}, z_{1})$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.coupling` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first word enters with its axes 0 and 1 exchanged, the second with its axes 1 and 2 exchanged and the third rotated by one axis. The sum is taken bit by bit.

**Definition 1.3 (The flux on a cell of the cube).**

$$\forall W \in \operatorname{Cube}, \forall i \in \operatorname{Fin}(8), \operatorname{cubeFlux}(W)(i) = \operatorname{coupling}(W(\operatorname{xor}(i, 1))_{n}, W(\operatorname{xor}(i, 2))_{n}, W(\operatorname{xor}(i, 4))_{n})$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cubeFlux` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The three neighbours of the vertex i are obtained by changing one of its three bits, which is the bitwise sum xor with 1, 2 or 4. The flux depends only on the public words of the neighbours.

**Definition 1.4 (One tick of the cube).**

$$\forall W \in \operatorname{Cube}, \forall i \in \operatorname{Fin}(8), \operatorname{cubeTick}(W)(i) = \operatorname{ringTick}_{\operatorname{cubeFlux}(W)(i)}(W(i))$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cubeTick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All eight cells make their tick at the same time, without masks.

**Definition 1.5 (A state of one cell given by three numbers).**

$$\begin{gathered}\forall p, n, u \in \mathbb{N}, \operatorname{cellOfNumbers}(p, n, u) =\\{} (([p]_{2}, [\lfloor p / 2 \rfloor]_{2}, [\lfloor p / 4 \rfloor]_{2}), ([n]_{2}, [\lfloor n / 2 \rfloor]_{2}, [\lfloor n / 4 \rfloor]_{2}), ([u]_{4}, [\lfloor u / 4 \rfloor]_{4}, [\lfloor u / 16 \rfloor]_{4}))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cellOfNumbers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The words p and n are written in base two and u in base four, the axis 0 having the lowest digit; [x]_m is the remainder of x modulo m. So 2 is the public word 010, the number 37 = 1 + 4 + 32 is the private word with the codes 1, 1, 2, and 38 = 2 + 4 + 32 is the one with the codes 2, 1, 2.

**Definition 1.6 (The twin states of the cube).**

$$\operatorname{twinWorlds} = \{W \in \operatorname{Cube} \mid \forall i \in \operatorname{Fin}(8), W(i) = \operatorname{cellOfNumbers}(0, 2, 37) \lor W(i) = \operatorname{cellOfNumbers}(0, 2, 38)\}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.twinWorlds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a twin state every cell has the public words p = 000 and n = 010 and the codes 1, 2 on the axes 1 and 2. On the axis 0 its code is 1 or 2, chosen freely for each of the eight cells.

**Theorem 1.7 (The common record of the twin states).**

$$\begin{gathered}\lvert \operatorname{twinWorlds} \rvert = 2^{8} \land\\{} (\forall W \in \operatorname{twinWorlds}, \forall t \in \mathbb{N}, \forall i \in \operatorname{Fin}(8),\\{} \operatorname{output}(\operatorname{cubeTick}^{t}(W)(i)) = \begin{cases}((0, 0, 0), (0, 1, 0)) & [t]_{3} = 0,\\{} ((0, 1, 0), (0, 1, 0)) & [t]_{3} = 1,\\{} ((0, 1, 0), (0, 0, 0)) & [t]_{3} = 2\end{cases})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/CoupledCube.twinWorlds_record` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are 256 twin states, and in each of them all eight cells have the public words (000, 010), (010, 010), (010, 000) at the times congruent to 0, 1 and 2 modulo three. So all twin states have the same public record for ever, and this record has period three.

In a twin state all cells show the same public word n, and the fluxes are (n_0 + n_1 + n_2, n_2, n_2), which is 100 at the times 0 and 1 and 000 at the time 2. Under these fluxes the axis 0 with the code 1 runs through the gates 1, 1 + yz, 0 and reads 1, 1, 0; with the code 2 it reads the bit of the axis 1, which is 1, 1, 0 as well. The two choices give the same readings, and after three ticks the public words and the codes return to their start.

**Definition 1.8 (The assertion that the record shows some private word).**

$$\begin{gathered}\operatorname{claim} \iff (\forall W, W' \in \operatorname{Cube},\\{} (\forall t \in \mathbb{N}, \forall i \in \operatorname{Fin}(8), \operatorname{output}(\operatorname{cubeTick}^{t}(W)(i)) = \operatorname{output}(\operatorname{cubeTick}^{t}(W')(i))) \implies\\{} \exists i \in \operatorname{Fin}(8), W(i)_{u} = W'(i)_{u})\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/CoupledCube.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The private word of a cell does not enter the flux on its neighbours, but it enters their future through the public words. One may ask whether an observer who sees the public words of all eight cells for ever can find the private word of at least one cell. The assertion says that two states with the same public record have the same private word on some cell.

**Theorem 1.9 (The record of the cube need not show any private word).**

$$\begin{gathered}\neg (\forall W, W' \in \operatorname{Cube},\\{} (\forall t \in \mathbb{N}, \forall i \in \operatorname{Fin}(8), \operatorname{output}(\operatorname{cubeTick}^{t}(W)(i)) = \operatorname{output}(\operatorname{cubeTick}^{t}(W')(i))) \implies\\{} \exists i \in \operatorname{Fin}(8), W(i)_{u} = W'(i)_{u})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/CoupledCube.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The twin state with the private word 37 on all cells and the twin state with the private word 38 on all cells have the same public record by the previous theorem, and their private words differ on every cell. So the complete public record can leave all eight private words undetermined at once.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.Cube`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cellOfNumbers`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.claim`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.coupling`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cubeFlux`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.cubeTick`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.result`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.twinWorlds`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/CoupledCube.twinWorlds_record`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/Indistinguishability](Indistinguishability.md)
