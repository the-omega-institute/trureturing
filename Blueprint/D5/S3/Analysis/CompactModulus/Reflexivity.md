# The universal compact-modulus property forces reflexivity

## Abstract

Every nonreflexive real Banach space admits the triangular obstruction.

**Theorem 1.1 (Necessity of reflexivity).**

Lean statement: `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Acknowledgement.* Pedro J. Paúl (1989). *New applications of Pták’s extension theorem to weak compactness*. URL: <https://dml.cz/dmlcz/102316>.

*Commentary.*

For a real Banach space the universal compact-modulus property forces the canonical map into the continuous bidual to be surjective.

Choose a norm-one bidual element outside the closed canonical image. Its norm distance from that image is positive. Restrict it to the functionals annihilating the preceding vectors and extend by Hahn–Banach. The difference factors through a finite coordinate space, so it is evaluation at a linear combination of the preceding vectors. The norm of the restriction is consequently bounded below by the distance to the canonical image.

Finite-coordinate separation puts the bidual evaluation vector in the closure of the image of the primal unit ball. This gives the next unit-ball vector with all the desired initial evaluations. Iteration gives the triangular array. A weak-star cluster point of the dual unit-ball sequence vanishes on its test vectors. If all the sequence’s evaluations at a point exceeded the positive threshold, the cluster-point evaluation would be at least that threshold.

The triangular obstruction rules out the defining estimate. Kasyanov’s Theorem 3.4 gives the sufficient direction in the paper. The Proposition and Theorem 3 on page 457 of Paúl provide an earlier route from weak functional boundedness to relative weak compactness.

## References

- Truth anchor: `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal`
- Dependency: [D5/S3/Analysis/CompactModulus/Obstruction](Obstruction.md)
