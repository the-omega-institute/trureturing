# Transverse cube-fiber accounting

## Abstract

Transverse cube-fiber accounting

**Theorem 1.1 (Deficits across affine four-dimensional fibers).**

$$\operatorname{card}\left(S\right) = s \land 0 \in S \land \operatorname{NegationClosed}\left(S\right) \land \operatorname{Independent}\left(u, v, w\right) \land \operatorname{Horizontal}\left(S, u, v, w\right) \land \operatorname{Outside}\left(z, u, v, w\right) \land \operatorname{Cap}\left(S, B, z\right) \land K \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.with_transverse_cube_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n and s be natural numbers, S and B finite subsets of the n-dimensional ternary space, and u, v, w and z ambient vectors. Let q be the deficit of z on B. Horizontal(S,u,v,w) says that S lies in the span of u, v and w, and Outside(z,u,v,w) says z lies outside it. Cap(S,B,z) means every shift in S has overlap on B at least that of z. The continuation K gives a contradiction for every finite ambient subspace W, every cube shift set D and every family of four-dimensional fibers C indexed by W with occupancy functions a, b and c in Fin 28, when the following conditions hold. D has size s, contains zero, and is closed under negation. Each of u, v and w that belongs to S supplies its corresponding coordinate direction in D. The values of a, b and c are the slice sizes at levels zero, one and two. Each direction d in D has local loss at most q on every fiber along the shift (d,0). The sum of the fiber residues is the size of B modulo 27, the sum of the spreads is at most q, and the sum of the horizontal deficits equals the deficit of S on B.

Identify a rank-three span with the ternary cube and adjoin an independent direction. A complementary subspace indexes the affine four-dimensional fibers. Horizontal shifts preserve each of the three cube slices, so their deficits sum across fibers and each directional deficit is bounded by the departing shift deficit. The departing shift cyclically permutes the slices. Its overlap is bounded by the sum of pairwise minima, which makes the slice spread a lower bound for its deficit.

**Theorem 1.2 (The exceptional seven-shift fiber).**

$$\operatorname{Exceptional}\left(C\right) \land (\forall d \in D, \operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d, 0\right) \leq 4) \implies 26 \leq 7\operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(\operatorname{Horizontal}\left(D\right), C\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.seven_exceptional_horizontal_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

C is a finite subset of the product of the cube and the ternary field. The slice cardinalities belong to Fin 28. Exceptional(C) means their multiset is {0,3,3} or {24,24,27}. The set D consists of zero and the three opposite coordinate pairs. Horizontal(D) lifts each d in D to (d,0). The cap applies to the loss of every such direction on C.

The seven shifts are zero and three opposite coordinate pairs. At occupancies zero, three and three, saturation of the ordinary deficit bound would force both nonempty slices to attain their score bounds. Each saturated slice supports at most one direction, while the cap of four requires overlap in all three directions. Complementing the fiber handles occupancies twenty-four, twenty-four and twenty-seven.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.seven_exceptional_horizontal_deficit`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers.with_transverse_cube_fibers`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSeventeenCertificate](JohnsonRaviSeventeenCertificate.md)
