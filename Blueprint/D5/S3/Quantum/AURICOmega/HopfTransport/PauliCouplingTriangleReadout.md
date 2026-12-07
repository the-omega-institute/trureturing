# Single Pauli readout with fourth-label leakage

## Abstract

One cross-axis Pauli readout determines three-label variation and gives a sharp bound with fourth-label leakage.

**Theorem 1.1 (One cross-axis readout recovers three-label variation).**

$$\begin{gathered}\forall p, r, q: \operatorname{Fin}\left(4\right)\to \mathbb{R}, \forall M, N: \operatorname{JointTable}, \forall k\in \operatorname{Fin}\left(6\right),\\(\operatorname{p}\left(3\right)=0 \land \operatorname{r}\left(3\right)=0 \land \sum_{i\in \operatorname{Fin}\left(4\right)}p(i)=\sum_{i\in \operatorname{Fin}\left(4\right)}q(i) \land \sum_{i\in \operatorname{Fin}\left(4\right)}r(i)=\sum_{i\in \operatorname{Fin}\left(4\right)}q(i) \land\\\operatorname{HasMarginals}\left(p, r, M\right) \land \operatorname{HasMarginals}\left(p, r, N\right) \land\\(\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(M, i\right)=\operatorname{q}\left(i\right)) \land (\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(N, i\right)=\operatorname{q}\left(i\right))) \Rightarrow\\\operatorname{TV}\left(M, N\right)=\frac{3}{4}\lvert \operatorname{coefficient}\left(M, \operatorname{index}\left(k\right)\right)-\operatorname{coefficient}\left(N, \operatorname{index}\left(k\right)\right)\rvert.\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout.three_label_readout_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of the six ordered pairs of distinct nonidentity axes, the coefficient is the corresponding product-character expectation. The matrices have common row marginal p, column marginal r, and XOR weights q. The fourth row and column vanish because their marginals vanish. With the same total row, column and XOR mass, the remaining triangle has a single circulation parameter. For two values of that parameter, the readout gap is twice their absolute difference. Total variation is three halves of that difference, which gives the factor three quarters.

**Theorem 1.2 (The single-readout bound with leakage is attained).**

$$\begin{gathered}\forall \delta, \varepsilon\in \mathbb{R}, \forall k\in \operatorname{Fin}\left(6\right),\\(0\le \delta \land 0\le \varepsilon) \Rightarrow\\(\forall p, r, q: \operatorname{Fin}\left(4\right)\to \mathbb{R}, \forall M, N: \operatorname{JointTable}, (\sum_{i\in \operatorname{Fin}\left(4\right)}p(i)=1 \land \operatorname{HasMarginals}\left(p, r, M\right) \land \operatorname{HasMarginals}\left(p, r, N\right) \land\\(\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(M, i\right)=\operatorname{q}\left(i\right)) \land (\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(N, i\right)=\operatorname{q}\left(i\right)) \land\\\operatorname{p}\left(3\right)+\operatorname{r}\left(3\right)\le \varepsilon \land \lvert \operatorname{coefficient}\left(M, \operatorname{index}\left(k\right)\right)-\operatorname{coefficient}\left(N, \operatorname{index}\left(k\right)\right)\rvert\le \delta) \Rightarrow\\\operatorname{TV}\left(M, N\right)\le \min(1, \frac{3}{4}\delta+6\varepsilon)) \land\\(\exists p, r, q: \operatorname{Fin}\left(4\right)\to \mathbb{R}, \exists M, N: \operatorname{JointTable}, \sum_{i\in \operatorname{Fin}\left(4\right)}p(i)=1 \land \operatorname{HasMarginals}\left(p, r, M\right) \land \operatorname{HasMarginals}\left(p, r, N\right) \land\\(\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(M, i\right)=\operatorname{q}\left(i\right)) \land (\forall i\in \operatorname{Fin}\left(4\right), \operatorname{xorWeight}\left(N, i\right)=\operatorname{q}\left(i\right)) \land\\\operatorname{p}\left(3\right)+\operatorname{r}\left(3\right)\le \varepsilon \land \lvert \operatorname{coefficient}\left(M, \operatorname{index}\left(k\right)\right)-\operatorname{coefficient}\left(N, \operatorname{index}\left(k\right)\right)\rvert\le \delta \land\\\operatorname{TV}\left(M, N\right)=\min(1, \frac{3}{4}\delta+6\varepsilon)).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout.sharp_single_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The readout tolerance is delta and the combined fourth-label marginal tolerance is epsilon. For the canonical axis pair, split the signed table difference into a triangle direction carrying the readout gap and a zero-gap part determined by the fourth row and column. A unit triangle direction has absolute readout gap four and entrywise absolute sum six. The zero-gap part has absolute sum at most six times the absolute sum of the fourth row and column, counting the corner in both. Common nonnegative marginals bound that boundary sum by twice the combined fourth-label weight. Total variation is half the full absolute sum. A simultaneous label permutation fixing the fourth label transfers the bound to every ordered cross-axis pair.

A normalized triangle pair has disjoint support, variation one, readout gap four thirds and no fourth-label weight. A second normalized pair has disjoint support, variation one, zero readout gap and combined fourth-label weight one sixth. The two signed differences agree in sign on every common nonzero cell. Mix the pairs with weights bounded by three quarters of delta and six times epsilon, then fill any remaining probability mass by adding the same point mass to both tables. The variation is the sum of the two weights, and it reaches the displayed minimum. The two attaining tables share p, r and q, which may vary with the tolerances and the selected axis pair.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout.sharp_single_readout`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingTriangleReadout.three_label_readout_tv`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation](PauliCouplingCirculation.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration](PauliCouplingReadoutCalibration.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../../TotalVariation/Metric.md)
