# Classification of the joint readings of two quaternion cells

## Abstract

The joint readings of two unit-quaternion cells with parameter -1 <= epsilon <= 1 are exactly the functions of two pairs that are invariant, positive semidefinite and consistent with the single-cell reading at the base point.

**Theorem 1.1 (Classification of the two-cell joint readings).**

$$(\exists! \varepsilon \in \mathbb{R},\ (-1 \le \varepsilon \land \varepsilon \le 1) \land \kappa = \kappa_{\varepsilon})\ \iff\ (\forall g, h, x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \kappa(g x h,g y h) = \kappa(x,y)) \land\ (\forall n \in \mathbb{N},\ \forall p:\operatorname{Fin} n \to \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \forall c:\operatorname{Fin} n \to \mathbb{R},\ 0 \le \sum_{i}\sum_{j} c_{i}c_{j} \kappa(p_{i},p_{j})) \land\ (\forall v \in \operatorname{unitary}(\mathbb{H}),\ \kappa(1,(v,1)) = k(1,v)) \land\ (\forall v \in \operatorname{unitary}(\mathbb{H}),\ \kappa(1,(1,v)) = k(1,v))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingClassification.existsUnique_reading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real function kappa of two pairs of unit quaternions is the joint reading kappa_epsilon(x, y) = k(x1, y1) k(x2, y2) + epsilon (1 - k(x1, y1))(1 - k(x2, y2)) for a unique parameter -1 <= epsilon <= 1 exactly when it is invariant under two-sided translation, has nonnegative finite Gram forms, and reads the pair (1, 1) against (v, 1) and against (1, v) as the single-cell reading k(1, v), where k(u, v) = (1 + inner(u, v))/2. Translation acts componentwise on pairs, by the product group structure, and 1 is the pair (1, 1). The theorem identifies the marginal readings of two cells with the family kappa_epsilon, whose Gram forms, least value and least feature ranks are described for the two-cell reading; in terms of the fair law c of the marginal reading the parameter is epsilon = 4 c(empty set) - 1.

Read as a function of configurations of two cells, kappa is then a marginal reading, so it is the mixture of a unique fair law c on the four sets of cells. The four fairness conditions give c(empty set) = c({1, 2}) = (1 + epsilon)/4 and c({1}) = c({2}) = (1 - epsilon)/4 with epsilon = 4 c(empty set) - 1, and nonnegativity of the weights is -1 <= epsilon <= 1. The overlap expansion of the joint reading identifies this mixture with kappa_epsilon. Conversely, for -1 <= epsilon <= 1 the joint reading has nonnegative Gram forms by the Gram criterion, is translation invariant because the single-cell reading is, and reads (1, 1) against (v, 1) as k(1, v) because k(1, 1) = 1. The parameter is the value of kappa_epsilon at a configuration and its joint flip, so it is unique.

Each condition on the right is needed. The joint reading with epsilon = 2 is invariant and satisfies both base-point conditions, but it has a negative Gram form at the four sign configurations (1, 1), (1, -1), (-1, 1) and (-1, -1), because its expansion has the negative weight (1 - 2)/4 = -1/4 on each single cell. Right invariance cannot be dropped: the function 1/4 + (inner(x1, y1) + inner(x2, y2))/4 + inner(x1 x2^(-1), y1 y2^(-1))/4 is invariant under left translation, has nonnegative Gram forms and satisfies both base-point conditions, but it is not invariant under right translation and is not a joint reading. Replacing the last term by inner(x1^(-1) x2, y1^(-1) y2)/4 gives the same failure for left invariance. The function k(x2, y2) is invariant, has nonnegative Gram forms and reads (1, 1) against (1, v) as k(1, v), but it reads (1, 1) against (v, 1) as one; k(x1, y1) fails the other base-point condition in the same way. These examples are checked by hand and are not part of the formal statement.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellReadingClassification.existsUnique_reading_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification](MarginalReadingClassification.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TwoCellReadingFeatureRank](TwoCellReadingFeatureRank.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionTwoPointHomogeneity](../QuaternionTwoPointHomogeneity.md)
