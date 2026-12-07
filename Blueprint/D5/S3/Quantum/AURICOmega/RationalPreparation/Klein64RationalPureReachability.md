# Rational preparation ranks for the Klein64 channel

## Abstract

Rank-one rational preparations have a three-square reachability criterion. Preparations of rank at most two attain the full rational density-input image.

Write S(x,z) for the two-by-two sheet matrix with diagonal entries (1+z)/2 and (1−z)/2 and off-diagonal entries x/2. The full output output(x,z) is S(x,z) tensored with I₄/4. Each step scales x by r and reverses z. The input M and target N are rational eight-by-eight matrices, and the depth is n = k + 1 for a natural number k. The formulas use the algebraic map step for rational r. The source's physical channel application uses 0 ≤ r ≤ 1.

**Theorem 1.1 (Rational pure-state sheet marginal).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rational_pure_sheet_marginal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rational_pure_sheet_marginal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the outer product of a nonzero rational eight-vector by its squared norm. For rational x and z, the partial trace over the four payload coordinates equals the full matrix S(x,z) for some such vector exactly when 1 − x² − z² is a sum of three rational squares.

**Theorem 1.2 (Exact rank-one reachability).**

$$\begin{aligned}&(\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land \operatorname{rank}(M)=1 \land (\operatorname{step}_{r})^{\circ(k+1)}(M)=N)\\&\Leftrightarrow \exists x,z \in \mathbb{Q}, (\exists i,j,l \in \mathbb{Q}, x^{2}+z^{2}+i^{2}+j^{2}+l^{2}=1) \land\\&\quad N=\operatorname{output}(r^{k+1}x,(-1)^{k+1}z)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rank_one_reachability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive semidefinite rational matrix of trace one and rank one is the outer product of a nonzero rational vector with itself divided by its squared length. A nonzero diagonal pivot gives a rational column spanning the matrix.

Identify the vector's two rows with quaternions v and w. If d is the sum of their squared norms, the sheet coordinates are twice the real part of w times the conjugate of v divided by d, and the difference of the squared norms divided by d. The three normalized imaginary coordinates complete the five squares to one. Conversely the quaternion pair with rows (1+z,0,0,0) and (x,i,j,l) realizes a solution, with the pair (0,1) covering z = −1.

**Theorem 1.3 (A target requiring a mixed input).**

$$r\neq0 \longrightarrow (\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land (\operatorname{step}_{r})^{\circ(k+1)}(M)=\operatorname{output}(\frac{3r^{k+1}}{4},0)) \land \neg(\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land \operatorname{rank}(M)=1 \land (\operatorname{step}_{r})^{\circ(k+1)}(M)=\operatorname{output}(\frac{3r^{k+1}}{4},0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.strict_mixed_pure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the algebraic map with r nonzero, the target with X = 3rⁿ/4 and Z = 0 pulls back to (3/4,0). The disk criterion gives a density input. The rank-one criterion would express 7/16 as three rational squares. Multiplying each square root by four would express seven as three rational squares. For 0 < r ≤ 1, this gives the source's mixed-input separation within the physical channel.

**Theorem 1.4 (Rank-one reachability at zero retention).**

$$(\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land \operatorname{rank}(M)=1 \land (\operatorname{step}_{0})^{\circ(k+1)}(M)=N) \Leftrightarrow \exists Z \in \mathbb{Q}, Z^{2}\le1 \land N=\operatorname{output}(0,Z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.zero_retention_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At r = 0 the first coordinate is erased. For each rational Z with Z² ≤ 1, choose the input z = (−1)ⁿ Z. Four rational squares represent 1−Z². Assign one of them to the discarded coordinate x and the other three to the rank-one criterion. Both endpoints occur.

**Theorem 1.5 (Rank at most two gives the full image).**

$$(\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land (\operatorname{step}_{r})^{\circ(k+1)}(M)=N) \Leftrightarrow (\exists M, \operatorname{PSD}(M) \land \operatorname{tr}(M)=1 \land \operatorname{rank}(M)\le2 \land (\operatorname{step}_{r})^{\circ(k+1)}(M)=N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rank_at_most_two_suffices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each disk point, take the matrix with entry S(x,z)_{st}/4 at ((s,i),(t,j)) for every payload pair i,j. Its sheet trace is S(x,z), it is positive semidefinite of trace one, and pulling back along the two-valued sheet projection gives rank at most two. The target above therefore has minimum input rank two for the algebraic map at each nonzero r, and in the physical channel for 0 < r ≤ 1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rank_at_most_two_suffices`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rank_one_reachability`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.rational_pure_sheet_marginal`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.strict_mixed_pure`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability.zero_retention_segment`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalGramCospectral](../RationalGramCospectral.md)
- Dependency: [D5/S3/Quantum/Entanglement/Marginals/RationalQubitMixedEndpoint](../../Entanglement/Marginals/RationalQubitMixedEndpoint.md)
