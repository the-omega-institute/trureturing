# When rationally moving readouts have equal observed laws

## Abstract

For two weight profiles on finitely many rational readouts, a strict excess at one index can disappear only through collision with an opposite excess. If the witness and the opposite residuals have defined fractions, the roots of those cross differences bound the number of equal-law samples.

**Theorem 1.1 (A separating observed mass and its exceptional parameters).**

$$|T| \le |E| \le \sum_{j \in J} \operatorname{deg} H_{ij}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/RationalReadoutCollision.rational_readout_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a finite set of indices. Over any field K, index j has readout rⱼ(t)=Pⱼ(t)/Qⱼ(t) for polynomials Pⱼ,Qⱼ. Readings use field division, so a zero denominator gives the value zero. For a real weight profile a, the observed mass at z is the sum of aⱼ over those indices with rⱼ(t)=z. The weights may be signed. Nonnegative profiles of total mass one give probability laws.

Fix i in S with aᵢ>bᵢ. Let J be the indices where aⱼ<bⱼ, and assume the cross difference Hᵢⱼ=PᵢQⱼ−PⱼQᵢ is a nonzero polynomial for every j in J. Call t regular for this witness if Qᵢ(t) and every Qⱼ(t) with j in J are nonzero. The other denominators can vanish. Let E be the union of the root sets of Hᵢⱼ over J, and B the sum of their degrees. At each regular t outside E the observed a-mass at rᵢ(t) is strictly greater than the b-mass there. Every finite set T of regular parameters giving equal laws is contained in E. The displayed inequalities bound the number of such samples by the total degree B.

At a regular parameter, an opponent takes the witness value precisely when their cross difference vanishes. At a regular parameter outside E, each contribution at the witness reading has nonnegative weight difference, and index i contributes strictly positively. The root bound counts distinct parameters even when several curves meet simultaneously.

Both regularity conditions matter. Put all a-mass on the first curve and all b-mass on the second. For the readings (1/t, 0/1), only the witness has a pole at zero and the cross difference is 1. For (0/1, 1/t), only the opponent has a pole there and the cross difference is −1. In each case both readings evaluate to zero at t=0, so the laws agree although E is empty. The nonzero cross-difference hypothesis matters even at regular parameters. Two copies of the constant reading 0/1 have identical laws at every parameter and their cross difference vanishes identically.

For example, compare equal probability masses on the moving values ±(1−t²)/(1+t²) with equal masses on the stationary values ±3/5 over the rationals. The denominator is always positive. Taking the branch r(t)=(1−t²)/(1+t²) as witness gives two opposite stationary branches, each with a quadratic cross difference. The two laws agree exactly at t=−2, −1/2, 1/2, 2, where the two supports coincide. This attains the bound B=4.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/RationalReadoutCollision.rational_readout_collision`
