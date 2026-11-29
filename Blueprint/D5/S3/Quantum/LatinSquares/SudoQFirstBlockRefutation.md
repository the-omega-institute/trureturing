# Higher-order quantum Sudoku first-block injectivity

## Abstract

A conjugate pair of quantum Sudoku grids has equal ordered first-block probabilities and a nonreal four-projector trace at every block side at least three.

**Definition 1.1 (Paired coordinates).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Coordinate`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Coordinate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

A block coordinate and an offset lie in ZMod N. The index (a,b) corresponds to the source's one-based index Na+b+1, using the standard residue representatives.

**Definition 1.2 (Labelled cells).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Cell`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Cell` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The first pair is the row and the second pair is the column.

**Definition 1.3 (Projector arrays).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Grid`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Grid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Every cell is a complex matrix on the paired coordinate basis of dimension N squared.

**Definition 1.4 (Outer product).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.projector`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.projector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The outer product of a vector with its adjoint is the matrix with entries v_i times the conjugate of v_j.

IsSudoku, CommonUnitary, firstBlockProbabilities, cycleTrace and Collision require [NeZero N]. For N = 0, ZMod 0 is the infinite type of integers. The hypothesis N ≥ 3 in the claim supplies [NeZero N].

**Definition 1.5 (Rank-one projections and the three identity sums).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.IsSudoku`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.IsSudoku` (`✓ std3`).

*Citation.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Every cell is an outer product of a vector with conjugate dot square one. This is the normalized rank-one orthogonal projection of Definition 2.1. The row sum varies the column pair, the column sum varies the row pair, and the block sum varies the two offsets at fixed block coordinates.

**Definition 1.6 (One unitary at fixed labels).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.CommonUnitary`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.CommonUnitary` (`✓ std3`).

*Citation.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Definition 2.2 requires a single unitary U satisfying Q_u = U P_u U adjoint at each fixed cell label.

**Definition 1.7 (Ordered first-block readout).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.firstBlockProbabilities`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.firstBlockProbabilities` (`✓ std3`).

*Citation.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The probability for outcome (s,t) at cell u is the real part of the trace of P at ((0,s),(0,t)) times P_u. The trace is real on projections of unit vectors, so this is Eq. (7.1) with the outcome index Ns+t+1.

**Definition 1.8 (One shifted basis).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.basisMatrix`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.basisMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

In block column one the matrix is the identity plus (i−1)/N times the all-ones matrix. Elsewhere it is the identity.

**Definition 1.9 (Tensor vector).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.wave`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.wave` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The first tensor factor is the basis vector with label s. The second factor is column t of the matrix chosen for block column c.

**Definition 1.10 (Phase grid).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.phaseGrid`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.phaseGrid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The cell at row (a,b), column (c,d) is the projector of the wave with first label b+c and second column label a+d. Proposition 17 and Eq. (11) of Paczos et al. give the tensor arrangement. The shifted basis matrix acts by phase i on the line of constant vectors and as the identity on its orthogonal complement.

**Definition 1.11 (Conjugate grid).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.conjugateGrid`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.conjugateGrid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Entrywise complex conjugation uses the paired coordinate basis. It sends each cell projector to the projector of its conjugate vector and preserves the identity sums.

**Definition 1.12 (Ordered obstruction cells).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleCells`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleCells` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Use (0,0;0,0), (0,−1;1,0), (0,0;0,1), (0,−1;1,1) in that order. The first tensor factor is the same in all four cells.

**Definition 1.13 (Four-projector trace).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleTrace`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleTrace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

The trace takes the product of the four projectors in the displayed order.

**Definition 1.14 (Certificate at a fixed block side).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Collision`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Collision` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

Both arrays satisfy the Sudoku predicate. Every cell is a self-adjoint idempotent of matrix rank one and trace one, the ordered first-block probability functions are equal, and all labelled pair traces agree as complex numbers. The first array's four-projector trace has imaginary part 2(N−2)/N cubed, the second array's trace is its complex conjugate, and the arrays are common-unitary inequivalent.

**Definition 1.15 (Direct first-block injectivity at some higher side).**

$$(\mathrm{claim}) \Leftrightarrow (\exists N:\mathbb{N}, N \geq 3 \land (\forall P,Q:\mathrm{Grid}\left(N\right), (\mathrm{IsSudoku}\left(P\right) \land \mathrm{IsSudoku}\left(Q\right) \land \mathrm{firstBlockProbabilities}\left(P\right) = \mathrm{firstBlockProbabilities}\left(Q\right)) \to \mathrm{CommonUnitary}\left(P, Q\right)))$$

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

There exists a natural number N at least three such that, for every pair P,Q of labelled grids at that side satisfying the Sudoku predicate, equality of their ordered first-block probability functions implies common-unitary equivalence.

**Definition 1.16 (A certified collision at every higher side).**

Lean statement: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.counterexample`

*Formalization.* `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.counterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

At every natural side N at least three, the returned pair is exactly (phaseGrid, conjugateGrid) and satisfies Collision. The normalized outer products have trace one. Each identity sum follows by reindexing the two free coordinates and using unitarity of the chosen basis matrices. The pair traces are the squares of the moduli of their vector overlaps. The four cyclic overlaps are alpha, conjugate beta, alpha, conjugate beta, with alpha=(N−1+i)/N and beta=(−1+i)/N. Their product has imaginary part 2(N−2)/N cubed, which is positive for N at least three. Cyclicity of trace and U adjoint times U equal to identity make this incompatible with common-unitary equivalence.

**Theorem 1.17 (First-block injectivity fails at every higher side).**

$$\neg (\mathrm{claim})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cunden-facchi-la-scala-ligabo-zyczkowski-2026-first-block-injectivity` (refuted) by `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cunden-facchi-la-scala-ligabo-zyczkowski-2026-first-block-injectivity","declaration_gid":"D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski (2026). *Reconstruction and geometry of 4 × 4 quantum Sudoku*. DOI: [10.48550/arxiv.2611.29420](https://doi.org/10.48550/arxiv.2611.29420). URL: <https://arxiv.org/abs/2611.29420v1>.

*Commentary.*

At any proposed side N at least three, the certified pair agrees on every ordered first-block probability and fails common-unitary equivalence. This settles the direct injectivity implication of Theorem 7.2(1) singled out from Section 9 Question (1).

## References

- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Cell`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Collision`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.CommonUnitary`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Coordinate`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.Grid`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.IsSudoku`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.basisMatrix`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.claim`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.conjugateGrid`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.counterexample`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleCells`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.cycleTrace`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.firstBlockProbabilities`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.phaseGrid`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.projector`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result`
- Truth anchor: `D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.wave`
- Dependency: [D5/S3/Observer/BornReduction](../../Observer/BornReduction.md)
