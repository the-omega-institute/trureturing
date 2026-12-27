# A Laurent kernel on the rational unit circle

## Abstract

Range, equality case, two-sided chord bounds, and Gram energy signs with an exact negative witness, for a rational Laurent kernel.

Nodes are complex numbers with rational real and imaginary parts, and a unit node has squared absolute value 1. For an integer k at least 2, put m = k - 1 and e = 1/(4(C(2k, k) - 1)), and write r = conj(x) y for two nodes x and y. The kernel K(k, x, y) is (2m + 2e + 2 Re(r) + 2 Re(r squared) + ... + 2 Re(r to the power m) - 2e Re(r to the power k)) divided by 4m. In the formal statements the order is k = n + 2 for a natural number n, nodes are the values of a sequence z, and equality of rational numbers is cross multiplication.

The energy E(k, w, z, N) of nodes z(0), ..., z(N - 1) with rational weights w is the sum of w(i) w(j) K(k, z(i), z(j)) over all i and j below N. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The kernel takes values between zero and one).**

$$\forall k, x, y, \left(\left(2 \le k \land \left|x\right|^{2} = 1\right) \land \left|y\right|^{2} = 1\right) \Rightarrow \left(0 \le \operatorname{K}\left(k, x, y\right) \land \operatorname{K}\left(k, x, y\right) \le 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the two nodes in question have to be unit nodes.

This is Omega.LagrangeSchur.RationalLaurentKernelRange.kernel_bounds.

**Theorem 1.2 (The defect controls the squared chord).**

$$\forall k, x, y, \left(\left(2 \le k \land \left|x\right|^{2} = 1\right) \land \left|y\right|^{2} = 1\right) \Rightarrow 4 \cdot \left|1 - \operatorname{conj}\left(x\right) \cdot y\right|^{2} \le 5 \cdot (4 \cdot (k - 1)) \cdot (1 - \operatorname{K}\left(k, x, y\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_coercivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit nodes the absolute value of 1 - conj(x) y is the length of the chord from x to y. The inequality therefore says that 1 - K is at least the squared chord divided by 5(k - 1). The formal statement says that the right side minus the left side is a nonnegative fraction.

This is Omega.LagrangeSchur.RationalLaurentKernelSeparation.kernel_coercivity.

**Theorem 1.3 (The squared chord controls the defect).**

$$\forall k, x, y, \left(\left(2 \le k \land \left|x\right|^{2} = 1\right) \land \left|y\right|^{2} = 1\right) \Rightarrow 1 - \operatorname{K}\left(k, x, y\right) \le \frac{\sum_{h=1}^{k - 1} h^{2}}{4 \cdot (k - 1)} \cdot \left|1 - \operatorname{conj}\left(x\right) \cdot y\right|^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_gap_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient is the sum of the squares 1, 4, ..., (k - 1) squared divided by 4(k - 1). For k = 2 it is 1/4. Together with the preceding theorem this bounds 1 - K on both sides by positive multiples of the squared chord at rational unit points, with constants that depend only on k. For a fixed k the defect of a sequence of pairs of rational unit points therefore tends to zero exactly when the chord does.

This is Omega.LagrangeSchur.RationalLaurentKernelRange.kernel_gap_upper_bound.

**Theorem 1.4 (The kernel is one only on the diagonal).**

$$\forall k, x, y, \left(\left(2 \le k \land \left|x\right|^{2} = 1\right) \land \left|y\right|^{2} = 1\right) \Rightarrow \left(\operatorname{K}\left(k, x, y\right) = 1 \Leftrightarrow x = y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of nodes means that the real parts and the imaginary parts are equal rational numbers.

This is Omega.LagrangeSchur.RationalLaurentKernelSeparation.kernel_eq_one_iff.

**Theorem 1.5 (At most k nodes have nonnegative energy).**

$$\forall k, w, z, N, \left(\left(2 \le k \land N \le k\right) \land (\forall i, i < N \Rightarrow \left|\operatorname{z}\left(i\right)\right|^{2} = 1)\right) \Rightarrow 0 \le \operatorname{E}\left(k, w, z, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.energy_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights are arbitrary rational numbers of either sign, and nodes may repeat. The formal statement writes N at most k as N + extra = k and the unit conditions as a finite conjunction over the indices below N.

This is Omega.LagrangeSchur.RationalLaurentNormalizedKernel.energy_nonnegative.

**Theorem 1.6 (Explicit 2k distinct unit nodes with negative energy).**

$$\forall k, 2 \le k \Rightarrow \left(\left(\left((\forall j, \left|\operatorname{node}\left(j\right)\right|^{2} = 1) \land (\forall i, j, \operatorname{node}\left(i\right) = \operatorname{node}\left(j\right) \Leftrightarrow i = j)\right) \land \operatorname{E}\left(k, \operatorname{weights}\left(k\right), node, 2 \cdot k\right) = -\frac{\operatorname{e}\left(k\right) \cdot 2^{2 \cdot (2 \cdot k - 1)} \cdot \operatorname{fact}\left(2 \cdot k - 1\right)^{2}}{2 \cdot (k - 1) \cdot \prod_{j=0}^{2 \cdot k - 1} (1 + j^{2})}\right) \land \operatorname{E}\left(k, \operatorname{weights}\left(k\right), node, 2 \cdot k\right) < 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.witness_energy_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here node(j) = (1 + ij)/(1 - ij), where i is the imaginary unit, so the real part is (1 - j squared)/(1 + j squared) and the imaginary part is 2j/(1 + j squared). The weight at j, for j from 0 to 2k - 1, is the integer weights(k, j) = (-1) to the power j times C(2k - 1, j) times (1 + j squared) to the power k - 1.

In the exact value fact is the factorial and e(k) = 1/(4(C(2k, k) - 1)). For k = 2 this gives fact(3) = 6, e(2) = 1/20 and the product 1 * 2 * 5 * 10 = 100, so the energy is -(1/20) * 64 * 36 / (2 * 100) = -72/125.

All frequencies below k cancel in the weighted sums, and only the term with the negative coefficient -2 e(k)/(4(k - 1)) remains. The last inequality follows from the exact value, because e(k), the powers, the factorial and the product are positive for k at least 2. It is stated separately so that the sign can be cited directly. The four parts are Omega.LagrangeSchur.RationalCayleyIdentifications.node_norm_one, RationalCayleyNodeInjective.node_equivalent_iff, RationalCayleyEnergyClosedFraction.normalized_energy_single_fraction and RationalLaurentNormalizedKernel.witness_energy_strictly_negative.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.energy_nonnegative`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_bounds`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_coercivity`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_eq_one_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.kernel_gap_upper_bound`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel.witness_energy_negative`
