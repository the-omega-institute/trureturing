# Repeated use of the two-cell rule

## Abstract

Folding the two-cell rule a b + epsilon (1 - a)(1 - b) over the single-cell readings of N unit-quaternion cells gives a marginal reading for every number of cells exactly when 0 <= epsilon <= 1.

**Definition 1.1 (Two-cell rule on reading values).**

$$F_{\varepsilon}(a,b) = a b + \varepsilon (1 - a)(1 - b)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.twoCellRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The joint reading of two cells with parameter epsilon depends on the two configurations only through the two single-cell readings a and b. The two-cell rule is that dependence, taken as an operation F_epsilon on real reading values. It is commutative, it has the value one as a neutral element because F_epsilon(1, b) = b, and it is associative. The affine map g(k) = k - epsilon (1 - k) satisfies g(F_epsilon(a, b)) = g(a) g(b) and g(1) = 1; for epsilon != -1 the map g is invertible, so F_epsilon is multiplication carried over by g. For epsilon = -1 the rule is a + b - 1, which is addition carried over by k -> k - 1. These identities are checked by hand and are not part of the formal statement.

**Definition 1.2 (Reading of N cells by the two-cell rule).**

$$\kappa^{(N)}_{\varepsilon}(x,y) = r_{0},\quad r_{N} = 1,\quad r_{a} = F_{\varepsilon}(k(x_{a},y_{a}),r_{a + 1})\quad (0 \le a < N)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For configurations x and y of N unit-quaternion cells, numbered 0 to N - 1, the reading is the right fold of the two-cell rule over the list of single-cell readings k(x_a, y_a) = (1 + inner(x_a, y_a))/2, starting from the value one: the last cell is combined with one, the cell before it with that result, and so on down to cell 0. For no cells the reading is the constant one, and for one cell it is the single-cell reading of that cell.

**Definition 1.3 (Weights of the reading of N cells).**

$$w^{(N)}_{\varepsilon}(\emptyset) = 1 - \frac{1}{2} \sum_{j = 0}^{N - 1} (\frac{1 - \varepsilon}{2})^{j},\quad w^{(N)}_{\varepsilon}(S) = \frac{(1 - \varepsilon)^{N - \lvert S \rvert} (1 + \varepsilon)^{\lvert S \rvert - 1}}{2^{N}}\quad (S \neq \emptyset)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The weights on the sets S of cells are polynomials in epsilon; no division by 1 + epsilon occurs. With t = (1 - epsilon)/2 the weight of the empty set is 1 for N = 0 and (1 - t - t^2 - ... - t^(N-1))/2 for N >= 1, and a nonempty set S has the weight (1 - epsilon)^(N - |S|) (1 + epsilon)^(|S| - 1) / 2^N.

**Theorem 1.4 (The order of the cells does not matter).**

$$\forall N \in \mathbb{N},\ \forall \varepsilon \in \mathbb{R},\ \forall \sigma \in \operatorname{Perm}(\operatorname{Fin} N),\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa^{(N)}_{\varepsilon}(x \circ \sigma,y \circ \sigma) = \kappa^{(N)}_{\varepsilon}(x,y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_comp_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Renumbering the cells by a permutation sigma does not change the reading. The two-cell rule is commutative and associative, so it is left commutative, F_epsilon(a, F_epsilon(b, c)) = F_epsilon(b, F_epsilon(a, c)), and a right fold of a left commutative operation does not change when the list is permuted. Through g(k) = k - epsilon (1 - k) this is the fact that a product of numbers does not depend on their order.

**Theorem 1.5 (Two cells give the joint reading).**

$$\forall \varepsilon \in \mathbb{R},\ \forall x, y:\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H}),\ \kappa^{(2)}_{\varepsilon}(x,y) = \kappa_{\varepsilon}((x_{0},x_{1}),(y_{0},y_{1}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two cells the fold is F_epsilon(k(x_0, y_0), F_epsilon(k(x_1, y_1), 1)) = F_epsilon(k(x_0, y_0), k(x_1, y_1)), which is the joint reading kappa_epsilon of the pairs (x_0, x_1) and (y_0, y_1) with the same parameter epsilon.

**Theorem 1.6 (Closed form for epsilon different from -1).**

$$\forall N \in \mathbb{N},\ \forall \varepsilon \in \mathbb{R},\ \varepsilon \neq -1 \implies \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa^{(N)}_{\varepsilon}(x,y) = \frac{\varepsilon + \prod_{a \in \operatorname{Fin} N} (k(x_{a},y_{a}) - \varepsilon (1 - k(x_{a},y_{a})))}{1 + \varepsilon}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_eq_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map g(k) = k - epsilon (1 - k) = (1 + epsilon) k - epsilon turns the two-cell rule into multiplication and sends the starting value one to one. Applied to the fold it gives g(reading) = product over the cells of g(k(x_a, y_a)), and solving (1 + epsilon) reading - epsilon = product for the reading gives the formula. The hypothesis epsilon != -1 is necessary: for epsilon = -1 the map g is the constant one, and at x = y the left side is one while the right side divides by zero, which Lean evaluates as zero.

With q = -epsilon the formula reads (epsilon * 1 + product of (k_a + q (1 - k_a))) / (1 + epsilon). This is the mixture of the constant reading one and the reading of independent cells, each cell read by k + q (1 - k), with the weights epsilon/(1 + epsilon) and 1/(1 + epsilon), which add up to one. Both weights are nonnegative exactly when epsilon >= 0. This rewriting is checked by hand and is not part of the formal statement.

**Theorem 1.7 (Mixture expansion for every epsilon).**

$$\forall N \in \mathbb{N},\ \forall \varepsilon \in \mathbb{R},\ \kappa^{(N)}_{\varepsilon} = \operatorname{mixture}_{w^{(N)}_{\varepsilon}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_eq_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every parameter, including epsilon = -1, the reading of N cells is the mixture of products of cell overlaps with the weights w^(N)_epsilon: the sum over the sets S of cells of w^(N)_epsilon(S) times the product of inner(x_a, y_a) over the cells a of S. For epsilon != -1 write g(k(x_a, y_a)) = (1 + epsilon)/2 inner(x_a, y_a) + (1 - epsilon)/2 and expand the product in the closed form over the sets of cells; multiplying the weights by 1 + epsilon gives exactly the coefficients of that expansion, with epsilon added on the empty set. Both sides are continuous in epsilon, so the identity extends to epsilon = -1.

**Theorem 1.8 (When the reading of N cells is a marginal reading).**

$$\forall \varepsilon \in \mathbb{R},\ \forall N \in \mathbb{N},\ \operatorname{IsMarginalReading}(\kappa^{(N)}_{\varepsilon}) \iff N \le 1 \lor (\varepsilon \le 1 \land \sum_{j = 1, ..., N - 1} (\frac{1 - \varepsilon}{2})^{j} \le 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.isMarginalReading_iteratedReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

By the mixture expansion and the classification of the marginal readings, the reading of N cells is a marginal reading exactly when all the weights w^(N)_epsilon(S) are nonnegative: translation invariance and the base-point condition hold for every epsilon, and the Gram forms of a mixture are nonnegative exactly when its weights are. With t = (1 - epsilon)/2 the weight of the empty set for N >= 1 is (1 - t - t^2 - ... - t^(N-1))/2, which is the reason for the sum in the criterion.

For N <= 1 the weights are 1 on the empty set of zero cells, and 1/2 and 1/2 for one cell, so the reading is a marginal reading for every epsilon. For N >= 2 the set of two cells has weight (1 - epsilon)^(N-2) (1 + epsilon) / 2^N and the set of N - 1 cells has weight (1 - epsilon) (1 + epsilon)^(N-2) / 2^N; their signs force -1 <= epsilon <= 1, and the empty set gives t + ... + t^(N-1) <= 1. Conversely, if epsilon <= 1 then t >= 0, the sum is at least t, so the sum bound gives t <= 1, that is epsilon >= -1, and then every weight is nonnegative.

For N = 2 the condition is -1 <= epsilon <= 1, the range of the joint readings of two cells. For N = 3 it is epsilon <= 1 and t + t^2 <= 1, that is 2 - sqrt(5) <= epsilon <= 1. For epsilon = -1 one has t = 1 and the sum is N - 1, so the reading is a marginal reading exactly for N <= 2. The conversions for N = 3 and epsilon = -1 are checked by hand and are not part of the formal statement.

**Theorem 1.9 (Marginal readings for every number of cells).**

$$\forall \varepsilon \in \mathbb{R},\ (\forall N \in \mathbb{N}, \operatorname{IsMarginalReading}(\kappa^{(N)}_{\varepsilon})) \iff 0 \le \varepsilon \land \varepsilon \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.forall_isMarginalReading_iteratedReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The readings of all numbers of cells are marginal readings exactly when 0 <= epsilon <= 1. For 0 <= epsilon <= 1 one has 0 <= t <= 1/2 with t = (1 - epsilon)/2, and the geometric sum t + ... + t^(N-1) is at most t/(1 - t) <= 1. For -1 < epsilon < 0 one has 1/2 < t < 1 and the sums t + ... + t^(N-1) increase to t/(1 - t) > 1, so they exceed one for large N. For epsilon = -1 the criterion fails at three cells, and for epsilon outside [-1, 1] it already fails at two cells.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.forall_isMarginalReading_iteratedReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.isMarginalReading_iteratedReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_comp_perm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_eq_div`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_eq_mixture`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedReading_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.iteratedWeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/IteratedTwoCellReading.twoCellRule`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification](MarginalReadingClassification.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TwoCellReading](TwoCellReading.md)
