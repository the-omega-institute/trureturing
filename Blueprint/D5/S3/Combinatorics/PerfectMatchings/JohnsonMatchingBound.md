# Johnson's Pfaffian bound for every perfect matching

## Abstract

Johnson's Pfaffian bound for every perfect matching.

**Theorem 1.1 (Johnson's Pfaffian bound for every perfect matching).**

$$\forall k \in \mathbb{N},\; \forall f \in \mathbb{R} \to \mathbb{R},\; \forall x \in Fin\left(2 \cdot k\right) \to \mathbb{R},\; \forall p \in P\left(k\right),\; PositiveOn\left(f, I\right) \land AntitoneOn\left(f, I\right) \land LogConvexOn\left(f, I\right) \land StrictMono\left(x\right) \Rightarrow \prod_{a \in LowerEndpoints\left(p\right)} f\left(x\left(p\left(a\right)\right) - x\left(a\right)\right) \le Pf\left(KernelSkew\left(f, x\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1` (`✓ std3`). ∎

*Resolves.* `Problems/johnson-2026-pfaffian-all-matchings` (proved) by `D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-2026-pfaffian-all-matchings","declaration_gid":"D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* William Johnson (2026). *Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds*. DOI: [10.48550/arXiv.2610.24371](https://doi.org/10.48550/arXiv.2610.24371). URL: <https://arxiv.org/abs/2610.24371v1>.

*Commentary.*

For every natural half-order and every perfect matching, the frozen signed Pfaffian bounds the unsigned kernel product. Write I for the positive half-line. The three kernel conditions hold on I, and StrictMono means the coordinates strictly increase. The product runs over lower endpoints of p. The matrix has the kernel entry above the diagonal, its negative transpose below it, and zero on the diagonal. The proof uses two-boundary coefficient positivity to delete an adjacent edge and then uses uncrossing and induction. The empty board has value one on both sides.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/CrossingDominanceNormalization](CrossingDominanceNormalization.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PfaffianAuthorMatching](PfaffianAuthorMatching.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian](TwoBoundaryPfaffian.md)
