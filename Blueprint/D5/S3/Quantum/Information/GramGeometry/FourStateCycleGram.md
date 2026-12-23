# Phase and dimension of a four-state Gram cycle

## Abstract

Four unit states with orthogonal opposite pairs have a single cycle phase. The positive overlap moduli determine its feasible arc and the least complex dimension at each phase.

**Definition 1.1 (The paired Gram matrix).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleGram`

*Formalization.* `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleGram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tuan-Yow Chien, Shayne Waldron (2013). *A characterisation of projective unitary equivalence of finite frames*. DOI: [10.1137/15M1042140](https://doi.org/10.1137/15M1042140). URL: <https://arxiv.org/abs/1312.5393v1>.

*Commentary.*

Number the states 0, 1, 2, 3 in paired order. Both diagonal blocks are the identity of size two. The upper-right block has rows (a, d conjugate(z)) and (b, c). The lower-left block is its adjoint. The cycle runs from 0 through 2, 1 and 3 back to 0.

**Definition 1.2 (The oriented Bargmann product).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleProduct`

*Formalization.* `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tuan-Yow Chien, Shayne Waldron (2013). *A characterisation of projective unitary equivalence of finite frames*. DOI: [10.1137/15M1042140](https://doi.org/10.1137/15M1042140). URL: <https://arxiv.org/abs/1312.5393v1>.

*Commentary.*

Multiply G(0,2), G(2,1), G(1,3), and G(3,0) in the directed cycle. In the paired Gram matrix the product is abcdz. Reversing the cycle conjugates the product.

**Definition 1.3 (The closed-form phase threshold).**

$$\operatorname{T}\left(a, b, c, d\right) = \frac{x \cdot y - (a \cdot d)^{2} - (b \cdot c)^{2}}{2 \cdot a \cdot b \cdot c \cdot d}$$

*Formalization.* `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phaseThreshold` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numerator is the product of the two residual diagonals minus the squares of ad and bc. The four positive moduli make the denominator positive.

**Theorem 1.4 (Feasibility at a fixed phase).**

$$\operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \Leftrightarrow a^{2} + b^{2} \le 1 \land c^{2} + d^{2} \le 1 \land \operatorname{Re}\left(z\right) \le \operatorname{T}\left(a, b, c, d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive real a, b, c, d and a unit complex z. The identity block reduces the test to the Hermitian Schur complement. Its diagonal is x, y and its upper off-diagonal is −w, where x = 1 − a² − b², y = 1 − c² − d², and w = ad conjugate(z) + bc. Positivity is equivalent to x ≥ 0, y ≥ 0, and xy ≥ |w|². Expanding |w|² gives (ad)² + (bc)² + 2abcd Re(z).

**Theorem 1.5 (Existence with the phase free).**

$$\exists z, (\left\lVert z \right\rVert = 1 \land \operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right)) \Leftrightarrow a^{2} + b^{2} \le 1 \land c^{2} + d^{2} \le 1 \land (a \cdot d - b \cdot c)^{2} \le x \cdot y$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive real a, b, c, d, the squared off-diagonal is smallest at phase −1, where it equals (ad − bc)². The two column bounds and this minimum give the full existence test.

**Theorem 1.6 (All phase intervals and endpoints).**

$$(\operatorname{T}\left(a, b, c, d\right) < -1 \Rightarrow \neg\operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right)) \land (\operatorname{T}\left(a, b, c, d\right) = -1 \Rightarrow (\operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \Leftrightarrow z = -1)) \land (-1 < \operatorname{T}\left(a, b, c, d\right) \land \operatorname{T}\left(a, b, c, d\right) < 1 \Rightarrow (\operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \Leftrightarrow \operatorname{arccos}\left(\operatorname{T}\left(a, b, c, d\right)\right) \le \left|\operatorname{arg}\left(z\right)\right|)) \land (1 \le \operatorname{T}\left(a, b, c, d\right) \Rightarrow \operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_ranges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the two column bounds, a threshold below −1 gives an empty set. At −1 there is one phase. For a threshold strictly between −1 and 1, the feasible points have absolute principal argument at least arccos of the threshold and form the closed arc containing −1. At 1 and above the entire unit circle is feasible. This angular description uses the monotonicity of cosine on [0, π].

**Theorem 1.7 (Ranks four, three, and two).**

$$(\operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 4 \Leftrightarrow \left\lVert w \right\rVert^{2} < x \cdot y) \land (\operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 3 \Leftrightarrow \left\lVert w \right\rVert^{2} = x \cdot y \land (0 < x \lor 0 < y)) \land (\operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 2 \Leftrightarrow x = 0 \land y = 0) \land (\operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 4 \lor \operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 3 \lor \operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.rank_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix real a, b, c, d and a unit phase z for which G is positive semidefinite. An invertible triangular congruence eliminates the cross block. This gives two dimensions from the identity and the remaining rank from the Schur complement. The residual determinant and trace distinguish its two positive eigenvalues, its single positive eigenvalue, and the zero matrix.

**Theorem 1.8 (The rank-two boundary).**

$$\operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) = 2 \Leftrightarrow a = c \land b = d \land a^{2} + b^{2} = 1 \land z = -1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.rank_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive real a, b, c, d and a unit phase z. Rank two forces the Schur complement to have rank zero. Its vanishing off-diagonal gives ad = bc and z = −1, and its two vanishing diagonals give unit column norms. These imply a = c and b = d. Conversely, the alternating moduli, the unit column norm, and phase −1 make the Schur complement zero.

**Theorem 1.9 (The least dimension of the normal Gram).**

$$\operatorname{NormalRealization}\left(\operatorname{G}\left(a, b, c, d, z\right), n\right) \Leftrightarrow \operatorname{PosSemidef}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \land \operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.normal_realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

NormalRealization means that four unit vectors in complex dimension n have exactly the indicated Gram. A Gram factor has the rank of its column span. For sufficiency take a positive semidefinite factor, write its columns in orthonormal coordinates of that span, and pad by zero coordinates to reach n.

**Theorem 1.10 (Realization of the prescribed overlaps and phase).**

$$\operatorname{CycleRealization}\left(a, b, c, d, z, n\right) \Leftrightarrow (a^{2} + b^{2} \le 1 \land c^{2} + d^{2} \le 1 \land \operatorname{Re}\left(z\right) \le \operatorname{T}\left(a, b, c, d\right)) \land \operatorname{rank}\left(\operatorname{G}\left(a, b, c, d, z\right)\right) \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycle_realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive a, b, c, d and a unit phase z. CycleRealization requires unit vectors, the two orthogonal opposite pairs, the first three moduli in directed order, and the product abcdz. Taking norms in the product identity and using |z| = 1 gives abc |G(3,0)| = abcd. Cancelling the positive factor abc recovers the fourth overlap modulus d. Rephase the first three directed edges to their positive moduli along the path from 0 to 3. The closing overlap becomes dz and its conjugate occupies entry (0,3). The rank of this normal Gram is the exact least dimension.

**Theorem 1.11 (Equal adjacent moduli).**

$$\operatorname{PosSemidef}\left(\operatorname{G}\left(r, r, r, r, z\right)\right) \Leftrightarrow r^{2} \cdot (2 + \left\lVert 1 + z \right\rVert) \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_iff` (`✓ std3`). ∎

*Citation.* Nathan Reff (2012). *Spectral Properties of Complex Unit Gain Graphs*. DOI: [10.1016/j.laa.2011.10.021](https://doi.org/10.1016/j.laa.2011.10.021). URL: <https://arxiv.org/abs/1110.4554v2>.

*Commentary.*

Fix any real r and a unit phase z. The residual diagonals coincide, so taking the nonnegative square root of the determinant bound gives the norm condition. The four-cycle gain adjacency A from Theorem 5.1 has eigenvalues in opposite pairs, and the smallest eigenvalue of I + rA is 1 − 2|r| max(|cos(θ/4)|, |sin(θ/4)|) when z = exp(iθ). This symmetric spectrum gives the same criterion for every real r.

**Theorem 1.12 (Equal moduli in angle coordinates).**

$$\operatorname{PosSemidef}\left(\operatorname{G}\left(r, r, r, r, \operatorname{exp}\left(i \cdot \theta\right)\right)\right) \Leftrightarrow r^{2} \cdot (2 + 2 \cdot \left|\operatorname{cos}\left(\frac{\theta}{2}\right)\right|) \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_angle_iff` (`✓ std3`). ∎

*Citation.* Nathan Reff (2012). *Spectral Properties of Complex Unit Gain Graphs*. DOI: [10.1016/j.laa.2011.10.021](https://doi.org/10.1016/j.laa.2011.10.021). URL: <https://arxiv.org/abs/1110.4554v2>.

*Commentary.*

Fix any real r and θ. Writing z = exp(iθ) changes |1 + z| to 2|cos(θ/2)| by the double-angle identity. The gain adjacency A has eigenvalues in opposite pairs, and the smallest eigenvalue of I + rA is 1 − 2|r| max(|cos(θ/4)|, |sin(θ/4)|), so the angular criterion holds for every real r by the symmetric spectrum.

**Theorem 1.13 (Positive definiteness at a fixed phase).**

$$\operatorname{PosDef}\left(\operatorname{G}\left(r, r, r, r, z\right)\right) \Leftrightarrow r^{2} \cdot (2 + \left\lVert 1 + z \right\rVert) < 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_posDef_iff` (`✓ std3`). ∎

*Citation.* Nathan Reff (2012). *Spectral Properties of Complex Unit Gain Graphs*. DOI: [10.1016/j.laa.2011.10.021](https://doi.org/10.1016/j.laa.2011.10.021). URL: <https://arxiv.org/abs/1110.4554v2>.

*Commentary.*

Fix any real r and a unit phase z. Equality in the semidefinite bound makes the Schur complement singular. The strict bound keeps its determinant positive. The opposite pairs in the gain-cycle spectrum give the least eigenvalue of I + rA as 1 − 2|r| max(|cos(θ/4)|, |sin(θ/4)|) for z = exp(iθ). Positive definiteness is equivalent to strict positivity of this eigenvalue.

**Theorem 1.14 (Positive definiteness at every unit phase).**

$$(\forall z, \left\lVert z \right\rVert = 1 \Rightarrow \operatorname{PosDef}\left(\operatorname{G}\left(r, r, r, r, z\right)\right)) \Leftrightarrow \left|r\right| < \frac{1}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_forall_posDef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nathan Reff (2012). *Spectral Properties of Complex Unit Gain Graphs*. DOI: [10.1016/j.laa.2011.10.021](https://doi.org/10.1016/j.laa.2011.10.021). URL: <https://arxiv.org/abs/1110.4554v2>.

*Commentary.*

For any real r, the largest value of |1 + z| over unit phases is 2, attained at z = 1. The same phase maximizes the spectral factor max(|cos(θ/4)|, |sin(θ/4)|) at 1. The smallest eigenvalue of I + rA there is 1 − 2|r|, so positive definiteness at every phase holds exactly when |r| < 1/2.

**Theorem 1.15 (Weighted cycles with identical lower-degree data).**

$$(\forall i j, \left\lVert G_{i,j} \right\rVert^{2} = \left\lVert H_{i,j} \right\rVert^{2}) \land (\forall i j k, G_{i,j} \cdot G_{j,k} \cdot G_{k,i} = H_{i,j} \cdot H_{j,k} \cdot H_{k,i}) \land \operatorname{cycleProduct}\left(G\right) = a \cdot b \cdot c \cdot d \cdot z \land \operatorname{cycleProduct}\left(H\right) = a \cdot b \cdot c \cdot d \cdot w \land (a \cdot b \cdot c \cdot d \ne 0 \Rightarrow (\operatorname{cycleProduct}\left(G\right) \ne \operatorname{cycleProduct}\left(H\right) \Leftrightarrow z \ne w))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.lower_degree_ambiguity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tuan-Yow Chien, Shayne Waldron (2013). *A characterisation of projective unitary equivalence of finite frames*. DOI: [10.1137/15M1042140](https://doi.org/10.1137/15M1042140). URL: <https://arxiv.org/abs/1312.5393v1>.

*Commentary.*

Fix real a, b, c, d and unit phases z and w. Let G and H be the paired matrices at z and w, respectively. The indices range independently over the four labels. A triple of distinct labels contains a zero opposite overlap. With exactly two labels its product is a squared overlap modulus, and with one label its product is 1. The products agree at arbitrary weights. When abcd is nonzero the oriented four-products distinguish the phases. If both matrices pass the feasibility test, the same comparison holds for realizable states. At a = b = c = d = 1/3 and phases 1 and −1, both matrices are positive definite by the uniform criterion and the oriented products are 1/81 and −1/81. Chien and Waldron's Example 2.5 gives the cycle ambiguity.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleGram`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycleProduct`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.cycle_realization_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_angle_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_forall_posDef_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.equal_modulus_posDef_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.lower_degree_ambiguity`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.normal_realization_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phaseThreshold`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_exists_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_feasible_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.phase_ranges`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.rank_cases`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram.rank_two_iff`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/CycleGramSupport](CycleGramSupport.md)
