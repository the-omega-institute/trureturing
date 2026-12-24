# Criteria for positive weights and for consistent families

## Abstract

The weights that a finite measure on [-1, 1] gives to sets of cells are positive when the measure has mass in (-1, 1), and for a set that is neither empty nor full only then. A family of marginal readings is consistent exactly when it does not depend on the order of the cells and the last cell can be removed when it is held equal.

**Theorem 1.1 (Positive weights of all sets of cells).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies 0 < \mu((-1, 1)) \implies\ \forall N, s \in \mathbb{N}, 0 < \operatorname{momentWeight}(k \mapsto \int q^{k} d\mu(q), N, s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.momentWeight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here momentWeight(m, N, s) is the weight that a sequence m gives to one set of s among N cells, defined in the module on consistent families of marginal readings. For s <= N and the moments of mu it is the integral of ((1 + q)/2)^(N-s) ((1 - q)/2)^s. A measure is carried by [-1, 1] when the complement of [-1, 1] has measure zero.

The integral is positive by the theorem on positive weights in the module on named members of the mixtures. The formula for moment weights on [-1, 1] and a power of two turn this into the statement. For s > N, where no set of s cells exists, the difference N - s is zero in Lean and the statement still holds.

**Theorem 1.2 (When the weight of a set of cells is positive).**

$$\forall \mu \in \operatorname{Measure}(\mathbb{R}),\ \mu(\mathbb{R}) < \infty \implies \mu(\mathbb{R} \setminus [-1, 1]) = 0 \implies \forall N, s \in \mathbb{N}, \ 0 < s \implies s < N \implies\ (0 < \operatorname{momentWeight}(k \mapsto \int q^{k} d\mu(q), N, s) \iff 0 < \mu((-1, 1)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.momentWeight_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weight of one set that is neither empty nor full already decides whether mu has mass in (-1, 1). If mu has no mass there, it sits on the two end points -1 and 1. The function (1 + q)^(N-s) (1 - q)^s vanishes at -1 because N - s > 0 and at 1 because s > 0, so the weight is zero. The other direction is the previous theorem.

The condition 0 < s < N is needed. The measure with mass one half at -1 and at 1 has no mass in (-1, 1). For N = 1 both of its weights, s = 0 and s = 1, are one half. For every N >= 1 its weights at s = 0 and at s = N are one half as well. A nonzero measure can also have a weight zero at N = 1: the point mass at 1 has weight zero at s = 1. These examples are checked by hand and not part of the formal statement.

For N >= 2 the case s = 1 and the previous theorem together show that all weights of sets of N cells are positive exactly when mu has mass in (-1, 1).

**Theorem 1.3 (Consistency from the order of the cells and the last cell).**

$$\operatorname{IsConsistentFamily}(f) \iff\ (\forall N \in \mathbb{N}, \operatorname{IsMarginalReading}(f_{N})) \land\ (\forall N \in \mathbb{N}, \forall \sigma \in \operatorname{Perm}(\operatorname{Fin} N), \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \ f_{N}(x \circ \sigma,y \circ \sigma) = f_{N}(x,y)) \land\ (\forall N \in \mathbb{N}, \forall x, y:\operatorname{Fin} (N + 1) \to \operatorname{unitary}(\mathbb{H}), \ x_{N} = y_{N} \implies f_{N + 1}(x,y) = f_{N}(x \circ \operatorname{castSucc},y \circ \operatorname{castSucc}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.isConsistentFamily_iff_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family f has one real function f_N of two configurations of N unit-quaternion cells for every N. The cells of a configuration of N + 1 cells are numbered from 0 to N, and castSucc lists the first N of them. The definition of a consistent family asks that a cell in any position can be removed when it is held equal. Here this is asked for the last cell only, and independence of the order of the cells is added.

Suppose that the three conditions on the right hold and that x and y agree in cell a. There is a permutation that puts cell a in the last place and keeps the order of the other cells. It does not change the reading, and then the last cell can be removed. What remains are the other N cells in their order, as the definition asks. In the other direction, the first condition is part of the definition, the last one is the definition for the last cell, and independence of the order is proved in the module on consistent families of marginal readings.

None of the three conditions follows from the other two. The family f_N = 0 fails only the first. The family that shows, in the module on consistent families, why any position is needed fails only the second. The product readings with the tensor reading in place of the member of two cells fail only the third: for three cells with the last one held equal, the product reading of the first two cells remains, not their tensor reading. These examples are checked by hand and not part of the formal statement.

The rank of a member also recognizes the tensor reading. For a consistent family and N >= 2, a feature map into a real Euclidean space of dimension 1 + 4^N exists exactly when f_N is the tensor reading. This follows from the least feature dimension of the members and the criterion for the tensor reading in the module on members of consistent families, because 1 + 4^N < 5^N. It is not a separate theorem here.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.isConsistentFamily_iff_last`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.momentWeight_pos`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyCriteria.momentWeight_pos_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies](ExchangeableReadingFamilies.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers](ExchangeableReadingMembers.md)
