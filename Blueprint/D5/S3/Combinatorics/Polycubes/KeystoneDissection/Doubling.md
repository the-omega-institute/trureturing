# The Doubling Theorem for Chair Tilings

## Abstract

Outside dimension two, a region that is bounded on one side in every coordinate direction has as many tilings by chairs as the same region enlarged by a power of two.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

A tiling of a region $F$ gives a tiling of the region of double size, by one application of $\operatorname{dissect}$. Are there other tilings of the larger region? In the plane there are many. In every other dimension there are none, as long as the region does not extend to infinity on both sides of some coordinate direction.

**Theorem 1.1 (The cells of an enlarged region).**

$$\begin{aligned}&\forall(d \in \mathbb{N})(F \subseteq \mathbb{Z}^{d})(k \in \mathbb{N})(x \in \mathbb{Z}^{d}),\\&\quad x \in \operatorname{double}^{k}(F) \Leftrightarrow (\lfloor x_{i}/2^{k} \rfloor)_{i} \in F\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.mem_iterate_double_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Enlarging $k$ times replaces the cell $z$ by the $2^{kd}$ cells $x$ with $2^{k}z_{i} \leq x_{i} < 2^{k}(z_{i} + 1)$ for all $i$.

**Theorem 1.2 (Doubling keeps the number of tilings).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;d \neq 2)(F \subseteq \mathbb{Z}^{d}),\\&\quad (\forall i, \;\operatorname{BddBelow}(\{ z_{i} \mid z \in F \}) \lor \operatorname{BddAbove}(\{ z_{i} \mid z \in F \})) \Rightarrow \forall(k \in \mathbb{N}),\\&\quad \quad \operatorname{BijOn}(\operatorname{dissect}^{k}, \{ \tau \mid \operatorname{IsTiling}(\tau, F) \}, \{ \tau \mid \operatorname{IsTiling}(\tau, \operatorname{double}^{k}(F)) \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

$\operatorname{BijOn}(f, A, B)$ says that $f$ restricts to a bijection from $A$ onto $B$. The hypothesis says that in every coordinate direction the entries of the cells of $F$ are bounded below or bounded above. Finite sets and subsets of an orthant are examples.

In particular $F$ and all its enlargements have the same number of tilings, finite or infinite. A region that has no tiling does not acquire one by enlargement.

For $d \geq 3$ the region has an outermost block, all neighbours of which on one side are empty. By `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock` this block contains a piece, and then the same holds for the next blocks. So every block contains a piece, and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks` applies. For $d = 1$ a chair is a single cell and every region has exactly one tiling.

Both hypotheses are needed. For $d = 2$ see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`. For $d \geq 3$ let $F$ be the whole space $\mathbb{Z}^{d}$, which has a tiling because each of its $2^{d}$ orthants has one. Translate a tiling $\operatorname{dissect}(\tau)$ by one unit along a coordinate axis. No piece of the translated tiling lies in a block $2z + Q_{d}$, so this tiling of $\mathbb{Z}^{d}$ is not obtained from the rule. The last example was checked by hand and is not compiled in Lean.

**Theorem 1.3 (Doubling a region without one cell).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d, \;d \neq 2)(F \subseteq \mathbb{Z}^{d})(z \in F)(y \in 2z + Q_{d}), \;\operatorname{Finite}(F) \Rightarrow\\&\quad \operatorname{BijOn}(\tau \mapsto \{ (2z + Q_{d}) \setminus \{ y \} \} \cup \operatorname{dissect}(\tau),\\&\quad \quad \{ \tau \mid \operatorname{IsTiling}(\tau, F \setminus \{ z \}) \}, \{ \tau \mid \operatorname{IsTiling}(\tau, \operatorname{double}(F) \setminus \{ y \}) \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.insert_dissect_bijOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Remove one cell $y$ from the enlarged region. It lies in the block of a cell $z$ of $F$. Every tiling of what remains contains the chair $(2z + Q_{d}) \setminus \{ y \}$, and the other pieces are the dissection of a tiling of $F$ without $z$.

For $d \geq 3$ the blocks other than $2z + Q_{d}$ are treated from the outside, each one from a side that does not contain the damaged block behind it. At the end all neighbours of the damaged block are saturated, and `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock` applies to it from every side. The proof uses that $F$ is finite.

By induction one obtains the tilings of a cube from which one cell was removed, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.insert_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.mem_iterate_double_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.dissect_bijOn_evenBlocks`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece](ForcedPiece.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
