# Octal Addresses of the Three-Dimensional Chair Are Forced

## Abstract

The eight pieces of the three-dimensional chair and the classes of cells with a common address are the only tilings of these chairs by unit chairs.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

In dimension three the cells of a chair of side $2^{n + 1}$ have addresses. A digit is an element of $B = \{ 0, 1 \}^{3}$, stored as three truth values, and it names one of the eight octants. An address is a word $a \in B^{n + 1}$ of $n + 1$ digits, and $\operatorname{init}(a) \in B^{n}$ is the word without its last digit. The first $n$ digits choose one of the eight smaller chairs at each scale, the last digit chooses a cell of the unit chair that is reached. The words $a$ with $\operatorname{valid}(n, o, a)$ are those whose last digit does not hit the notch of the unit chair, and $\operatorname{decode}(n, o, a)$ is the cell with address $a$. These functions, the predicate $\operatorname{cell}$ of the scaled chair with side $2^{n + 1}$ and notch octant $o$, and the coordinates of the pieces are defined in `D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses`.

**Theorem 1.1 (The address classes are the only tiling).**

$$\begin{aligned}&\forall(n \in \mathbb{N})(o \in B)(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{3})),\\&\quad \operatorname{IsTiling}(\tau, \{ p \in \mathbb{Z}^{3} \mid \operatorname{cell}(2^{n}, o, p) \}) \Leftrightarrow\\&\quad \quad \tau = \{ \{ p \in \mathbb{Z}^{3} \mid \exists a \in B^{n + 1}, \;\operatorname{valid}(n, o, a) \land \operatorname{init}(a) = w \land \operatorname{decode}(n, o, a) = p \} \mid w \in B^{n} \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses.isTiling_cell_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take all cells whose address begins with a given word $w$ of $n$ digits. These $8^{n}$ sets are unit chairs, they tile the chair of side $2^{n + 1}$, and no other tiling exists. The addresses are thus determined by the shape of the chair alone, up to the names of the digits.

That the classes form a tiling is seen by induction on $n$, one digit at a time. Uniqueness is the case $d = 3$ of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`. For $n = 0$ there is one empty word and one piece.

**Theorem 1.2 (The eight pieces are forced).**

$$\begin{aligned}&\forall(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{3})),\\&\quad \operatorname{IsTiling}(\tau, \{ p \in \mathbb{Z}^{3} \mid \operatorname{cell}(2, p) \}) \Leftrightarrow\\&\quad \quad \tau = \{ \{ p \in \mathbb{Z}^{3} \mid \exists u \in \mathbb{Z}^{3}, \;\operatorname{cell}(1, u) \land \operatorname{place}(1, i, u) = p \} \mid i \in \mathbb{N}, \;i < 8 \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses.isTiling_bareChair_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{cell}(s, p)$ says that $p$ lies in the chair of side $2s$ with the upper corner cube removed, and $\operatorname{place}(1, i, u)$ is the position of the cell $u$ of a unit chair in the $i$-th of eight placements. Both are defined in `D5/S3/Combinatorics/Polycubes/BareChair`, where `D5/S3/Combinatorics/Polycubes/BareChair.subdivision` shows that the eight placed chairs cover every cell of the chair of side four exactly once. The present statement adds that no other tiling exists. In Lean the triples of `D5/S3/Combinatorics/Polycubes/BareChair` are nested pairs, and the points of $\mathbb{Z}^{3}$ are translated to them coordinate by coordinate.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.subdivision`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses.isTiling_bareChair_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ChairAddresses.isTiling_cell_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/BareChair](../BareChair.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses](../ChairTelescopingAddresses.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings](ForcedTilings.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/BareChair](../BareChair.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses](../ChairTelescopingAddresses.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
