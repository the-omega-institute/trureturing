# Explicit candidates for all maximizing diameters

## Abstract

Each nonempty residue class modulo twice the leaf cap contributes at most two diameters. The score uses the signed budget n−1−d and the full groups and remainder correction from ScoreSums.

**Theorem 1.1 (The residue-class quadratic).**

$$\operatorname{score}(n,c,d)=A(c)\cdot d^{2}+B(c,m,r)\cdot d+C(n,c,m,r,\operatorname{parity}(s),\operatorname{parity}(q))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.score_on_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let n, c, s and k be integers with c nonzero. Put d = s+2ck, r = (n−1−s) mod c, m = n−1−r and q = (n−1−s) div c. A, B and C denote the leading, linear and constant coefficients of the quadratic, with integer inputs cast to rationals. The leaf-budget remainder and the parities of the diameter and quotient are fixed on each residue class. In these coordinates Equation (8) is a quadratic in the diameter.

**Theorem 1.2 (Rounded and clipped vertices in each class).**

$$\operatorname{ArgmaxOn}(f,L,U,k)\Leftrightarrow (k=\operatorname{kfloor}\land f(\operatorname{kceil})\le f(\operatorname{kfloor}))\lor (k=\operatorname{kceil}\land f(\operatorname{kfloor})\le f(\operatorname{kceil}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.residue_argmax_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let n, c, s and k be integers with c at least two. Let L and U be the first and last feasible lattice indices of the class s, and assume L is at most U. Set f(j) to the score at s+2cj. The symbols kfloor and kceil denote the clamped floor and ceiling indices. The leading coefficient is negative in the source degree range. Taking the floor and ceiling of the vertex in integer lattice coordinates and clipping to the feasible interval supplies both possible maximizers of the class.

**Theorem 1.3 (All winners across the candidate set).**

$$\operatorname{MaximizesScore}(n,c,d)\Leftrightarrow d\in \operatorname{Candidates}(n,c)\land (\forall e\in \operatorname{Candidates}(n,c),\operatorname{score}(n,c,e)\le \operatorname{score}(n,c,d))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.maximizesScore_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let n, c and d be integers with c at least two. MaximizesScore means d is feasible and its rational score is at least that of every feasible integer diameter. Compare the exact rational score over the union of the class candidates. The equivalence preserves every tied winner. Representatives are selected from the 2c integers from 0 through 2c−1. Discarding empty classes can only reduce that count. Each remaining class supplies at most two diameters, one from the clamped floor and one from the clamped ceiling. Their union therefore has at most 4c distinct diameters. For c = Δ−2, at most 4(Δ−2) distinct candidate scores suffice to find all winners.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.maximizesScore_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.residue_argmax_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.score_on_residue`
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums](ScoreSums.md)
