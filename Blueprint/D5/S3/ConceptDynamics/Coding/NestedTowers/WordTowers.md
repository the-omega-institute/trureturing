# Towers of 64-bit words

## Abstract

A four by four by four block of voxels coded in one 64-bit word gives a concrete tower: eight bit tests between consecutive words, exactly two towers with all free bits equal to one, and exact counts of stacks and periodic towers.

A cube of $4 \times 4 \times 4$ voxels, each occupied or empty, fits into one 64-bit word: the voxel with coordinates $x, y, z \in \{0, 1, 2, 3\}$ is the bit number $x+4y+16z$. The cube consists of eight octants of $2 \times 2 \times 2$ voxels. The last octant of each word is used as a window: its eight voxels say which octants of the word one layer below are completely occupied.

A bi-infinite sequence of words that satisfies this rule is a word tower. In the general language of towers of tiles, a tile is a table with eight rows, one for each octant, and the readout of a row is the logical AND. The present page states the results directly for words.

The bit number $i$ of a word $x$ is written $x[i]$ and counted from the least significant bit $x[0]$. A word is identified with a number between zero and $2^{64}-1$, and $\operatorname{and}$ is the bitwise operation. The set $\mathbb{B}$ is $\{0, 1\}$.

**Definition 1.1 (Positions of the voxels in the lowest octant).**

$$\begin{aligned}&(\operatorname{o}(0), \operatorname{o}(1), \operatorname{o}(2), \operatorname{o}(3), \operatorname{o}(4), \operatorname{o}(5), \operatorname{o}(6), \operatorname{o}(7))=(0, 1, 4, 5, 16, 17, 20, 21)\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.octOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If $j$ has the binary digits $j=x+2y+4z$, then $\operatorname{o}(j)=x+4y+16z$.

**Definition 1.2 (The mask of an octant).**

$$\begin{aligned}&\forall j \in \{0, 1, ..., 7\},\;\operatorname{mask}(j)=2^{2\operatorname{o}(j)} \cdot 3342387\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.octMask` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number $3342387$ is $330033$ in hexadecimal notation. Its ones are at the eight positions $\operatorname{o}(0), ..., \operatorname{o}(7)$. Multiplication by the power of two moves the lowest octant to the octant $j$.

**Definition 1.3 (Word towers).**

$$\begin{aligned}&\forall (w : \mathbb{Z} \to \operatorname{BitVec}(64)),\;\operatorname{WordTower}(w) \Leftrightarrow\\&\quad \forall (k : \mathbb{Z}),\;\forall j \in \{0, 1, ..., 7\},\;(w_{k+1}[42+\operatorname{o}(j)]=1 \Leftrightarrow w_{k} \operatorname{and} \operatorname{mask}(j)=\operatorname{mask}(j))\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.IsWordTower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bits $42+\operatorname{o}(j)$ form the last octant. The test on the right says that all eight voxels of the octant $j$ of the layer $k$ are occupied.

**Definition 1.4 (The bit of a voxel).**

$$\begin{aligned}&\forall j \in \{0, 1, ..., 7\},\;\forall v \in \{0, 1, ..., 7\},\;\operatorname{bit}(j, v)=2\operatorname{o}(j)+\operatorname{o}(v)\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.cellBit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the bit number of the voxel $v$ of the octant $j$.

**Definition 1.5 (The tile of a word).**

$$\begin{aligned}&\forall (x : \operatorname{BitVec}(64)),\;\forall j \in \{0, 1, ..., 7\},\;\forall v \in \{0, 1, ..., 7\},\;\operatorname{tile}(x)(j, v)=x[\operatorname{bit}(j, v)]\end{aligned}$$

*Formalization.* `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.wordTile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row $j$ of the tile lists the voxels of the octant $j$.

**Theorem 1.6 (The complete description of word towers).**

$$\begin{aligned}&\forall (I : \operatorname{Type})(q : (I \to \mathbb{B}) \to \mathbb{B})(M : \operatorname{BitVec}(64)),\;I=\{0, 1, ..., 7\} \Rightarrow q=\operatorname{allEq}_{1} \Rightarrow M=2^{64}-1-\sum_{j=0}^{7} 2^{42+\operatorname{o}(j)} \Rightarrow\\&\quad \operatorname{Bijective}(\operatorname{tile} : \operatorname{BitVec}(64) \to (I \to I \to \mathbb{B}))\\&\quad \land (\forall (w : \mathbb{Z} \to \operatorname{BitVec}(64)),\;\operatorname{WordTower}(w) \Leftrightarrow \operatorname{Tower}_{7, q}(k \mapsto \operatorname{tile}(w_{k})))\\&\quad \land (\forall (w : \mathbb{Z} \to \operatorname{BitVec}(64)),\;\operatorname{WordTower}(w) \Rightarrow \forall (k : \mathbb{Z}),\;(w_{k}[63]=1 \Leftrightarrow w_{k-2}=2^{64}-1))\\&\quad \land \{w \mid \operatorname{WordTower}(w) \land \forall (k : \mathbb{Z}),\;w_{k} \operatorname{and} M=M\}=\{k \mapsto 2^{64}-1, k \mapsto 2^{63}-1\}\\&\quad \land (\forall (L : \mathbb{N}),\;1 \leq L \Rightarrow \lvert \{(w_{k}, w_{k+1}, ..., w_{k+L-1}) \mid \operatorname{WordTower}(w),\;k \in \mathbb{Z}\} \rvert=2^{56L+8})\\&\quad \land \forall (n : \mathbb{N}),\;1 \leq n \Rightarrow \lvert \{w \mid \operatorname{WordTower}(w) \land \forall (k : \mathbb{Z}),\;w_{k+n}=w_{k}\} \rvert=2^{56n}+1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.word_towers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A sequence of tiles $t_{k}$ satisfies $\operatorname{Tower}_{7, q}$ if $t_{k+1}(7, j)=q(t_{k}(j, \cdot))$ for all $k$ and $j$. The readout $\operatorname{allEq}_{1}$ is one exactly on the row of eight ones. So word towers are the towers of tiles with eight rows, the marked row $7$ and the readout AND.

The highest bit of a word says whether the word two layers below is completely occupied. The number $M$ has ones at the $56$ positions outside the window; in hexadecimal notation it is $33$ followed by $FF$, $33$ and five times $FF$. Even if all these free bits are one in every layer, two word towers remain: the constant word with $64$ ones, and the constant word in which only the highest bit is zero.

A stack of $L$ consecutive words has $56L$ free bits, and the window of its lowest word contributes eight more. A periodic tower is determined by its $56n$ free bits in one period, except when they are all one, which gives the additional tower.

The positions $\operatorname{bit}(j, v)$ run through all numbers from zero to $63$ exactly once, because each number has a unique expansion in base four with three digits and each digit is $2a+b$ with bits $a$ and $b$. This gives the first two parts. The others are the general theorems for the readout AND with eight indices.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.IsWordTower`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.cellBit`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.octMask`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.octOffset`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.wordTile`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.word_towers`
- Dependency: [D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts](UniversalReadouts.md)
