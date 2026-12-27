# The Plane as the Exceptional Dimension

## Abstract

In the plane the number of tilings of a scaled L-tromino grows doubly exponentially, and two is the only positive dimension in which scaled chairs or cubes without one cell can have more than one tiling.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

For $d \geq 1$, $d \neq 2$ a chair enlarged by a power of two has exactly one tiling by unit chairs, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`. This section describes the plane, where the unit chairs are the L-trominoes. For $o \in Q_{2}$ let

$$
\begin{aligned}&N_{o}(k) = \lvert \{ \tau \mid \operatorname{IsTiling}(\tau, \operatorname{double}^{k}(K_{o})) \} \rvert \quad (k \in \mathbb{N})\end{aligned}
$$

be the number of tilings of the L-tromino enlarged by the factor $2^{k}$. These numbers are finite.

**Theorem 1.1 (The number of tilings of a scaled L-tromino).**

$$\begin{aligned}&\forall(o \in Q_{2}),\\&\quad (\forall k \leq 1, \;N_{o}(k) = 1) \land N_{o}(2) = 409 \land (\forall k \geq 2, \;409^{4^{k - 2}} \leq N_{o}(k))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Walter Trump (2026). *OEIS A396671 — Number of distinct tilings of an L-tromino of order n by elementary L-trominoes*. URL: <https://oeis.org/A396671>.

*Commentary.*

The L-tromino and its double have one tiling. The next enlargement already has $409$. After that the number of tilings grows at least like a double exponential in $k$, that is, exponentially in the number $3 \cdot 4^{k}$ of cells.

The lower bound is obtained by cutting the large figure into $4^{k - 2}$ L-shaped regions of scale four. Each of them can be tiled independently in $409$ ways, and different choices give different tilings. The bound is not sharp. For $k = 3$ it is $409^{4} = 27982932961$, and the table of Trump gives $19464993703121249$ tilings.

The value $409$ appears in this table, sequence A396671 of the On-Line Encyclopedia of Integer Sequences, as the entry for the scale factor four. The proof given here evaluates a recursion inside the proof checker, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount`.

**Theorem 1.2 (Uniqueness fails only in the plane).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(k \in \mathbb{N})(o \in Q_{d}),\\&\quad \operatorname{ExistsUnique}(\tau \mapsto \operatorname{IsTiling}(\tau, \operatorname{double}^{k}(K_{o}))) \Leftrightarrow d \neq 2 \lor k \leq 1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In particular, for a chair of positive dimension all enlargements have a unique tiling if and only if the dimension is not two. The tiling is then the $k$-fold dissection of $K_{o}$.

The difference between the plane and higher dimensions is local. In dimension three and higher the shape of the boundary forces a chair into each block of side two, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock`. That argument needs three different coordinate directions.

**Theorem 1.3 (The cube without one cell).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(k \in \mathbb{N})(y \in \mathbb{Z}^{d}, \;\forall i, \;0 \leq y_{i} < 2^{k}),\\&\quad \operatorname{ExistsUnique}(\tau \mapsto \operatorname{IsTiling}(\tau, \{ x \in \mathbb{Z}^{d} \mid \forall i, \;0 \leq x_{i} < 2^{k} \} \setminus \{ y \}))\\&\quad \quad \Leftrightarrow d \neq 2 \lor k \leq 2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Solomon W. Golomb (1954). *Checker Boards and Polyominoes*. DOI: [10.1080/00029890.1954.11988548](https://doi.org/10.1080/00029890.1954.11988548).

*Commentary.*

The removed cell may be any cell of the cube. A tiling is found from the largest scale downwards. The cube of side $2^{k}$ is made of $2^{d}$ cubes of half the side. One of them contains $y$. The others lose the cell next to the centre, and the lost cells form a chair. In the plane this construction is due to Golomb, who proved that a square board of side $2^{k}$ without one cell can be tiled by L-trominoes.

Outside the plane there is no other tiling. This follows by induction on $k$ from `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.insert_dissect_bijOn`. In the plane the squares of side one, two and four without one cell also have one tiling. For side four this is a count of the sixteen cases, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount`.

From side eight on the tiling in the plane is not unique. A square of side $2^{k}$ with $k \geq 3$ from which one cell was removed can be cut into L-shaped regions of scale four and one square of side four without a cell. The square has a tiling, and each L-shaped region has $409$ tilings.

For $k = 0$ the region is empty and the tiling has no pieces.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.insert_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece.exists_piece_subset_evenBlock`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling](Doubling.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings](ForcedTilings.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount](PlaneCount.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount](PlaneCount.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
