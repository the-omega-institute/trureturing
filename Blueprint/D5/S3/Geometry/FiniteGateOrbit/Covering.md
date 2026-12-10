# Exact finite H,T state-orbit covering

## Abstract

Exact finite H,T state-orbit covering

**Theorem 1.1 (Reachability by chronological words).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.mem_orbit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.mem_orbit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

At any natural budget L, a point belongs to the recursively defined orbit exactly when a word of length at most L reaches it. Start at (0,0,1) and read the letters from left to right. The H action sends (x,y,z) to (z,−y,x), and T sends it to ((x−y)/√2,(x+y)/√2,z). Each literal letter costs one step. The empty word is allowed.

**Theorem 1.2 (Angular covering radius).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

At every budget, the supremum over unit directions of the nearest reachable-state angle equals arccosine of the signed minimum support height. The finite orbit attains each maximum dot product. Arccosine reverses the order, and the continuous support attains its minimum on the compact unit sphere.

**Theorem 1.3 (Centered closed balls).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For any budget and any nonnegative radius r, the centered closed Euclidean ball of radius r is contained in the orbit hull exactly when r is at most the signed minimum support height. Evaluating at r times a minimizing unit direction gives necessity. A separating functional for an exterior point, represented by its Euclidean normal, gives sufficiency.

**Theorem 1.4 (Seven sharp signed support margins).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

Write d = √2 and b = d−1. The finite support certificates use the first-arrival layers at lengths zero through six. Starting with the empty word, representatives of the successive layers are H, HT, {HTT, HTH}, {HTTT, HTTH, HTHT}, {HTTTT, HTTTH, HTTHT, HTHTT, HTHTH}, and {HTTTTH, HTTTTT, HTTTHT, HTTHTH, HTHTTT, HTHTHT}. Every new endpoint is generated by applying H or T to a preceding first arrival and removing the earlier orbit. The exact coordinate transitions and pairwise distinctness give layer sizes 1, 1, 1, 2, 3, 5 and 6, hence cumulative sizes 1, 2, 3, 5, 8, 13 and 19. At budgets zero through six the margins are −1, −1/√2, −1/√(5−2d), −1/√(5+2d), 0, 1/√7 and 1/√(5−2d). The first four lower bounds follow from nonnegative combinations of active states, with equality along the opposite supporting vector. The two signed Y poles and the nonnegative z coordinates give zero at budget four. At budget five the polar constraints bound the squared norm by seven, attained by (b,1,−1−d). At budget six the poles and the equatorial octagon bound the squared norm by 5−2d, attained by (−1,b,−1).

**Theorem 1.5 (Least budgets for containing the center).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For every natural budget L, the origin belongs to the hull exactly when L is at least four, and belongs to its ambient interior exactly when L is at least five. A zero-radius closed ball detects containment and a positive-radius ball detects interior. Hull inclusion preserves both properties as the budget grows.

**Theorem 1.6 (All worst directions at budgets six through eight).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.plateau_minimizers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.plateau_minimizers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

Put d = √2, a = d/2, b = d−1 and R = √(5−2d). At budget 6 + n for n in Fin 3, a unit direction has height 1/R exactly when its multiple by R belongs to the corresponding list. The seven vectors at six are (−1,±b,±1) with independent signs, (1,b,−1) and (±b,1,−1). At seven the list is (−1,−b,1), (−1,−b,−1) and (−1,b,−1). At eight it is (−1,−b,−1) alone. The pole and equatorial octagon inequalities force |z| = 1 and the absolute equatorial coordinates to be 1 and b in some order at squared norm R². The other nine exact orbit points select the seven feasible vectors at six. The orbit recurrence tests a vector and both transpose images against the preceding feasible list. The transposes preserve the norm, with Hᵀ = H and Tᵀ(x,y,z) = (a(x+y),a(y−x),z).

**Theorem 1.7 (Exact margin at budgets six through eight).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For every natural budget L with 6 ≤ L ≤ 8, the margin equals 1/√(5−2√2). Orbit inclusion supplies the lower bound from budget six. Normalizing (−1,−b,−1), which survives at all three budgets, attains the bound.

**Theorem 1.8 (First strict covering improvement at budget nine).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For every natural budget L ≥ 9, the margin is strictly greater than 1/√(5−2√2). At nine the transpose of H sends the sole budget-eight survivor (−1,−b,−1) to (−1,b,−1), which fails the budget-eight test. Compactness gives a minimizing unit direction, so the absence of feasible vectors of norm R yields strictness at nine. Nesting preserves the strict lower bound at later budgets. Since the margins are in [−1,1], their arccosines give equal covering radii at six, seven and eight and a strictly smaller radius at nine.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_plateau`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.margin_strict`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.mem_orbit_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.plateau_minimizers`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds`
