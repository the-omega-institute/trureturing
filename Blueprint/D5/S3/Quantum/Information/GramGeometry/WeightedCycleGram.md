# Feasibility and rank of weighted chordless Gram cycles

## Abstract

Positive adjacent weights and a unit closing phase determine feasibility and complex rank on a chordless cycle with prescribed zero nonedges.

**Definition 1.1 (The fixed-zero cycle).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.cycleGram`

*Formalization.* `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.cycleGram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nathan Reff (2012). *Spectral Properties of Complex Unit Gain Graphs*. DOI: [10.1016/j.laa.2011.10.021](https://doi.org/10.1016/j.laa.2011.10.021). URL: <https://arxiv.org/abs/1110.4554v2>.

*Commentary.*

Use n = m + 4 labels. In block order, the m + 2 consecutive interior vertices come first and the two endpoints come last. The diagonal is one. Successive interior edges have real weights b, the two path attachments have weights a and c, and the oriented edge from the last endpoint back to the first has entry dz. The reverse entry is d conjugate(z). Every nonedge entry is zero. At common positive modulus r, the unit-gain cycle spectrum gives the Gram spectrum by scaling by r and adding one to each eigenvalue.

**Theorem 1.2 (Positive definiteness of the interior).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.interior_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.interior_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the full matrix is positive semidefinite, the first attachment weight is nonzero, and every interior edge weight is nonzero. An interior kernel vector extended by zero at the endpoints has full quadratic form zero, hence is in the full kernel. The first endpoint equation and the successive interior row equations force every coordinate to vanish.

**Theorem 1.3 (Schur reduction).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.posSemidef_iff_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.posSemidef_iff_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same nonzero weight hypotheses, the full matrix is positive semidefinite exactly when the interior B is positive definite and the two-endpoint Schur complement is positive semidefinite. For invertible B and attachment columns E, the residual is A − E* B⁻¹ E, with A the endpoint block.

**Theorem 1.4 (Rank under elimination).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_eq_add_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_eq_add_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If B is positive definite, the two invertible block triangular factors reduce the rank to n − 2 plus the rank of the residual.

**Theorem 1.5 (The three inverse entries).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.inverse_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.inverse_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Riaz A. Usmani (1994). *Inversion of a Tridiagonal Jacobi Matrix*. DOI: [10.1016/0024-3795(94)90414-6](https://doi.org/10.1016/0024-3795(94)90414-6). URL: <https://www.sciencedirect.com/science/article/pii/0024379594904146>.

*Commentary.*

Let D be the determinant of the interior, L its leading minor of order n − 3, R its trailing minor of the same order, and C its edge product. When D ≠ 0, the ordinary inverse has first and last diagonal entries R/D and L/D and upper corner σC/D with σ = (−1)^(n−1). The corner cofactor minor is lower triangular with the interior weights on its diagonal. The endpoint specialization of the inverse theorem on p. 413 assumes D ≠ 0. The Lean identity also covers D = 0, when the totalized matrix inverse is zero and each quotient by D evaluates to zero.

**Theorem 1.6 (Feasibility at a unit phase).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aniruddha Samanta, M. Rajesh Kannan (2021). *Gain distance matrices for complex unit gain graphs*. DOI: [10.1016/j.disc.2021.112634](https://doi.org/10.1016/j.disc.2021.112634). URL: <https://arxiv.org/abs/2101.11558v1>.

*Commentary.*

For positive interior weights, positive a and a unit phase z, feasibility requires B positive definite, s and t nonnegative, and st at least d² + ρ² − 2σdρ Re(z). These conditions suffice. Here s = 1 − a²R/D, t = 1 − c²L/D, and ρ = acC/D. The quantity on the right is the squared modulus of d conjugate(z) − σρ. For positive weights, Section 4, Theorem 4.1 gives an independent spectral identity. The unique cycle contributes −2aCcd Re(z) to the constant coefficient of the characteristic polynomial of the weighted gain adjacency. The Gram characteristic polynomial is obtained by translating the argument by one.

**Theorem 1.7 (Exact rank on the feasible set).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_cases`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rank is n for strict inequality. At equality it is n − 1 if s or t is positive. It is n − 2 exactly when both residual diagonals vanish. These cases exhaust the feasible set.

**Theorem 1.8 (Least complex realization dimension).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.realization_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A family of unit vectors in complex dimension k has the prescribed Gram matrix exactly when that matrix is positive semidefinite and has rank at most k. A Gram factor has the same rank as its Gram matrix. Choosing an orthonormal basis of the span of its columns attains the lower bound, and adding zero coordinates gives the larger dimensions.

**Theorem 1.9 (A vanishing residual diagonal).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_at_zero_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_at_zero_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive weights and a feasible unit phase, either zero residual diagonal forces the closing modulus to equal ρ and the phase to equal σ. The determinant inequality forces the off-diagonal to vanish.

**Theorem 1.10 (All corank-two cycles).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.corank_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.corank_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive weights and a unit phase, the matrix is positive semidefinite of rank n − 2 exactly when B is positive definite, a = √(D/R), c = √(D/L), d = C/√(LR), and z = σ. The diagonal equations determine the positive square roots and the off-diagonal equation determines the closing modulus and phase.

**Theorem 1.11 (Completion of a positive definite interior).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.complete_corank_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.complete_corank_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive definite unit-diagonal interior with positive adjacent weights gives positive completed weights. At these weights the only feasible phase is σ and its rank is n − 2.

**Theorem 1.12 (Five distinct moduli).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.unequal_five_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.unequal_five_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrew Arroyo, Faye Castro, Jake Fillman (2023). *On the Number of Closed Gaps of Discrete Periodic One-Dimensional Operators*. DOI: [10.48550/arXiv.2308.12373](https://doi.org/10.48550/arXiv.2308.12373). URL: <https://arxiv.org/abs/2308.12373v1>.

*Commentary.*

Take the two interior weights to be 1/3 and 1/2. Then D = 23/36, L = 8/9, and R = 3/4. The squared moduli around the cycle are 23/27, 1/9, 1/4, 23/32, and 1/24. The corresponding Gram matrix is realized by unit vectors exactly at phase +1 in dimensions at least three. Theorem 1.9(b), equation (1.11), gives these positive edge weights in the purely off-diagonal five-period Jacobi family with two closed gaps. Setting α = 1/3 and β = 1/2 gives the same tuple starting at the first interior edge. The Gram phase and dimension follow from the Schur criterion.

**Theorem 1.13 (The oriented product in path gauge).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.normalized_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.normalized_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tuan-Yow Chien, Shayne Waldron (2013). *A characterisation of projective unitary equivalence of finite frames*. DOI: [10.1137/15M1042140](https://doi.org/10.1137/15M1042140). URL: <https://arxiv.org/abs/1312.5393v1>.

*Commentary.*

Multiplying the oriented entries around the cycle gives aCcd times z. The modulus of the product is aCcd for positive weights and a unit phase. Division by that modulus recovers z. Example 2.5 exhibits the cycle product in an equal-modulus realization.

**Theorem 1.14 (Diagonal unitary normalization).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.gauge_raw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.gauge_raw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tuan-Yow Chien, Shayne Waldron (2013). *A characterisation of projective unitary equivalence of finite frames*. DOI: [10.1137/15M1042140](https://doi.org/10.1137/15M1042140). URL: <https://arxiv.org/abs/1312.5393v1>.

*Commentary.*

Start with arbitrary nonzero complex entries on the oriented edges, their conjugates on reverse edges, ones on the diagonal, and zeros on every nonedge. Diagonal phases given by conjugates of successive normalized prefix products make all path entries positive. The closing phase is the original oriented product divided by its modulus. Theorem 3.2 uses the corresponding spanning-tree recovery of edge phases.

**Theorem 1.15 (Positivity and rank in any gauge).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.raw_cycle_invariants`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.raw_cycle_invariants` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal unitary congruence preserves positive semidefiniteness and rank, so the path-gauge criterion applies to the original labelled cycle.

**Theorem 1.16 (Existence and a singleton phase).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_exists_and_tight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_exists_and_tight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every interior edge weight b(i) is positive, a > 0, c > 0, and d > 0. There exists a feasible unit phase exactly when B is positive definite, both residual diagonals are nonnegative, and st is at least (d − ρ)². With these positive weights, a positive definite B and nonnegative residual diagonals, equality gives exactly the phase σ, including when both diagonals are positive.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.complete_corank_two`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.corank_two_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.cycleGram`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.feasible_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.gauge_raw`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.interior_posDef`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.inverse_entries`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.normalized_product`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_at_zero_diagonal`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.phase_exists_and_tight`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.posSemidef_iff_residual`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_cases`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.rank_eq_add_residual`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.raw_cycle_invariants`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.realization_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram.unequal_five_state`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/CycleGramSupport](CycleGramSupport.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram](FourStateCycleGram.md)
