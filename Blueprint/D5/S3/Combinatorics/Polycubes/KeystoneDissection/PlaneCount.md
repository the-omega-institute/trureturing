# Counting Tilings of an L-Shaped Region

## Abstract

The square of side eight without one quadrant has exactly 409 tilings by L-trominoes.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

In the plane a unit chair is an L-tromino. The region $\operatorname{double}^{2}(K_{\mathbf{1}})$ is the square of side eight without its upper right quadrant. It has $48$ cells, so a tiling has $16$ pieces. This section counts its tilings. Write $t(R)$ for the number of tilings of a finite region $R$.

The count rests on one observation. Fix a cell $x$ of $R$. In every tiling exactly one piece covers $x$. After removing it, a tiling of the rest remains. Hence

$$
\begin{aligned}&\forall(R \subseteq \mathbb{Z}^{2}, \;\operatorname{Finite}(R))(x \in R), \;t(R) = \sum_{T \in C(R, x)}t(R \setminus T)\\&C(R, x) = \{ T \subseteq R \mid \operatorname{IsChair}(T) \land x \in T \}\end{aligned}
$$

where $t(\emptyset) = 1$. At most twelve L-trominoes contain a given cell, so the sum is short.

A region inside the square of side eight is coded by a natural number below $2^{64}$. The binary digit in position $8j + i$ says whether the cell $(i, j)$ belongs to the region. Removing a piece becomes an operation on numbers. In each step the cell with the largest number is chosen, so that only pieces reaching back to smaller numbers have to be tried. An induction on the size of the code shows that the recursion on numbers counts tilings. The value for the region above is

$$
\begin{aligned}&t(\operatorname{double}^{2}(K_{\mathbf{1}})) = 409\end{aligned}
$$

The proof checker evaluates the recursion itself. No result of an external program is used. The number enters `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`, where it is compared with the single tiling that exists in every other positive dimension.

The same recursion is evaluated for the sixteen squares of side four without one cell. The value is $1$ each time. This is used in `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_cube_diff_singleton_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling](Doubling.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
