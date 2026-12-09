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

**Theorem 1.2 (Exact first arrivals and cumulative orbit).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.first_arrivals`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.first_arrivals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For every budget L from zero through six, the frontier equals the corresponding first-arrival list as a set, and the orbit is the cumulative list through L. Apply H and T to the previous frontier, remove states already reached, and check all resulting coordinates using the square-root-two identity. Applying a letter to a state from a shorter prefix can only produce a state already in the orbit.

**Theorem 1.3 (Distinct reachable states).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.orbit_count`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

The reachable states at budgets zero through six number 1, 2, 3, 5, 8, 13 and 19, respectively. The first-arrival lists have disjoint entries, certified by the exact coordinate inequalities.

**Theorem 1.4 (Angular covering radius).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

At every budget, the supremum over unit directions of the nearest reachable-state angle equals arccosine of the signed minimum support height. The finite orbit attains each maximum dot product. Arccosine reverses the order, and the continuous support attains its minimum on the compact unit sphere.

**Theorem 1.5 (Centered closed balls).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For any budget and any nonnegative radius r, the centered closed Euclidean ball of radius r is contained in the orbit hull exactly when r is at most the signed minimum support height. Evaluating at r times a minimizing unit direction gives necessity. A separating functional for an exterior point, represented by its Euclidean normal, gives sufficiency.

**Theorem 1.6 (Seven sharp signed support margins).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

Write d = √2 and b = d−1. At budgets zero through six the margins are −1, −1/√2, −1/√(5−2d), −1/√(5+2d), 0, 1/√7 and 1/√(5−2d). The first four lower bounds follow from nonnegative combinations of active states, with equality along the opposite supporting vector. The two signed Y poles and the nonnegative z coordinates give zero at budget four. At budget five the polar constraints bound the squared norm by seven, attained by (b,1,−1−d). At budget six the poles and the equatorial octagon bound the squared norm by 5−2d, attained by (−1,b,−1).

**Theorem 1.7 (Least budgets for containing the center).**

Lean statement: `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry, §16.3, Finite Gate Words and Three-Dimensional Polytope Approximation*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/a26b31804da6167c59890a752a1be9d0d476d074/books/quantum-geometry/en/ch16-s08-finite-gate-polytopes.md>.

*Acknowledgement.* Ken Matsumoto and Kazuyuki Amano (2008). *Representation of Quantum Circuits with Clifford and π/8 Gates*. DOI: [10.48550/arXiv.0806.3834](https://doi.org/10.48550/arXiv.0806.3834). URL: <https://arxiv.org/abs/0806.3834v1>.

*Acknowledgement.* Brett Giles and Peter Selinger (2019). *Remarks on Matsumoto and Amano's normal form for single-qubit Clifford+T operators*. DOI: [10.48550/arXiv.1312.6584](https://doi.org/10.48550/arXiv.1312.6584). URL: <https://arxiv.org/abs/1312.6584v2>.

*Commentary.*

For every natural budget L, the origin belongs to the hull exactly when L is at least four, and belongs to its ambient interior exactly when L is at least five. A zero-radius closed ball detects containment and a positive-radius ball detects interior. Hull inclusion preserves both properties as the budget grows.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.closedBall_subset_hull`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.coveringRadius_eq`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.exact_margins`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.first_arrivals`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.mem_orbit_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.orbit_count`
- Truth anchor: `D5/S3/Geometry/FiniteGateOrbit/Covering.wrapping_thresholds`
