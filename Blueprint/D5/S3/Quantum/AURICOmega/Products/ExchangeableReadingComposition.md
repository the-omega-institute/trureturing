# Consistent families that compose by one binary operation

## Abstract

A consistent family of marginal readings with the value epsilon at two flipped cells takes at three flipped cells a value between -epsilon (1 - epsilon) and epsilon (1 - epsilon). One binary operation gives the reading of two blocks of cells from the readings of the blocks exactly when this value is epsilon (1 - epsilon), and then the family is the iterated two-cell rule.

**Definition 1.1 (Replacing two cells).**

$$\operatorname{IsPairReplaceable}(f) \iff\ \forall N \in \mathbb{N}, \forall p, q:\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H}), \forall r, s:\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H}), \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \ f_{2}(p,q) = f_{2}(r,s) \implies\ f_{2 + N}(\operatorname{append}(p,x),\operatorname{append}(q,y)) = f_{2 + N}(\operatorname{append}(r,x),\operatorname{append}(s,y))$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.IsPairReplaceable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On this page f has one real function f_N of two configurations of N unit-quaternion cells for every N, and append(p, x) lists the cells of p and then the cells of x. The family f is pair replaceable when two pairs of two-cell configurations with the same two-cell reading can replace each other in the presence of any further cells. The definition does not ask that f is consistent.

**Definition 1.2 (Composing two blocks of cells).**

$$\operatorname{IsCompositional}(f) \iff\ \exists F:\mathbb{R} \to \mathbb{R} \to \mathbb{R}, \forall N, M \in \mathbb{N}, \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \forall u, v:\operatorname{Fin} M \to \operatorname{unitary}(\mathbb{H}), \ f_{N + M}(\operatorname{append}(x,u),\operatorname{append}(y,v)) = F(f_{N}(x,y),f_{M}(u,v))$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.IsCompositional` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The family f is compositional when one operation F on real numbers gives the reading of two blocks of cells from the readings of the two blocks. The same F serves for all numbers of cells, zero included, and for all configurations. F is any function of two real numbers. It is not assumed to be continuous, commutative or associative.

**Theorem 1.3 (Upper bound at three flipped cells).**

$$\operatorname{IsConsistentFamily}(f) \implies \operatorname{flipValue}(f,3) \le \operatorname{flipValue}(f,2) \cdot (1 - \operatorname{flipValue}(f,2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David J. Meer; Eric R. Weeks (2024). *Bounded distributions place limits on skewness and larger moments*. DOI: [10.1371/journal.pone.0297862](https://doi.org/10.1371/journal.pone.0297862). URL: <https://arxiv.org/abs/2308.05006v2>.

*Commentary.*

Write m_k = flipValue(f, k) for the value of f_k when all k cells are flipped, and epsilon = m_2. By the module on consistent families of marginal readings, a consistent family f consists of the readings of a probability measure mu on [-1, 1] with mean zero, and m_k is the integral of q^k. By the module on the two-cell member, 0 <= epsilon <= 1.

The function (1 - q)(q + epsilon)^2 is nonnegative on [-1, 1]. It equals epsilon^2 + (2 epsilon - epsilon^2) q + (1 - 2 epsilon) q^2 - q^3. With mass one, mean zero and second moment epsilon its integral is epsilon (1 - epsilon) - m_3. So m_3 <= epsilon (1 - epsilon).

In terms of mu this is a known bound. Meer and Weeks bound the skewness of a distribution with maximum value x_max, mean m and standard deviation sigma > 0 from above by 1/delta - delta, where delta = sigma/(x_max - m). The bound also holds when x_max is only an upper bound of the values. For mean zero, values at most 1 and variance epsilon it reads m_3 <= epsilon (1 - epsilon). The proof here integrates one nonnegative polynomial and includes epsilon = 0.

The hypothesis that f is consistent is necessary. The constant functions f_N = 1 give m_2 = m_3 = 1, and 1 <= 0 is false. This example is checked by hand and not part of the formal statement.

**Theorem 1.4 (Lower bound at three flipped cells).**

$$\operatorname{IsConsistentFamily}(f) \implies -(\operatorname{flipValue}(f,2) \cdot (1 - \operatorname{flipValue}(f,2))) \le \operatorname{flipValue}(f,3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.neg_le_flipValue_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David J. Meer; Eric R. Weeks (2024). *Bounded distributions place limits on skewness and larger moments*. DOI: [10.1371/journal.pone.0297862](https://doi.org/10.1371/journal.pone.0297862). URL: <https://arxiv.org/abs/2308.05006v2>.

*Commentary.*

The image of mu under q -> -q is again a probability measure on [-1, 1] with mean zero. Its readings form a consistent family whose value at k flipped cells is (-1)^k m_k. This family has the same epsilon and the value -m_3 at three flipped cells, and the upper bound for it is the lower bound for f. Written for mu itself, epsilon (1 - epsilon) + m_3 is the integral of (1 + q)(q - epsilon)^2.

This is the skewness bound of Meer and Weeks for a distribution with values at least x_min, mean m and standard deviation sigma > 0: the skewness is at least delta - 1/delta, where delta = sigma/(m - x_min). For mean zero, values at least -1 and variance epsilon it reads m_3 >= -epsilon (1 - epsilon).

The constant functions f_N = -1 give m_2 = m_3 = -1, and 2 <= -1 is false, so the hypothesis that f is consistent is necessary here as well. This example is checked by hand and not part of the formal statement.

**Theorem 1.5 (The upper bound is attained only by the iterated two-cell rule).**

$$\operatorname{IsConsistentFamily}(f) \implies\ (\operatorname{flipValue}(f,3) = \operatorname{flipValue}(f,2) \cdot (1 - \operatorname{flipValue}(f,2)) \iff \forall N \in \mathbb{N}, f_{N} = \kappa^{(N)}_{\operatorname{flipValue}(f,2)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here kappa^(N)_epsilon is the reading iteratedReading of N cells: the two-cell rule twoCellRule(epsilon, a, b) = a b + epsilon (1 - a)(1 - b), folded over the single-cell readings. Among the consistent families with a given epsilon, this family and no other has the value epsilon (1 - epsilon) at three flipped cells.

If m_3 = epsilon (1 - epsilon), the integral of the nonnegative function (1 - q)(q + epsilon)^2 is zero, so q = 1 or q = -epsilon almost everywhere. At these two points q^k equals (epsilon + (-epsilon)^k)/(1 + epsilon) + (1 - (-epsilon)^k)/(1 + epsilon) q. The mean is zero, so m_k = (epsilon + (-epsilon)^k)/(1 + epsilon) for every k. These are the values of the iterated rule at flipped cells, and a consistent family is determined by its values at flipped cells. Conversely, the formula with k = 3 gives epsilon (1 - epsilon).

**Theorem 1.6 (When a consistent family is compositional).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \operatorname{TFAE} [\operatorname{IsPairReplaceable}(f),\ \operatorname{IsCompositional}(f),\ (\forall N \in \mathbb{N}, f_{N} = \kappa^{(N)}_{\operatorname{flipValue}(f,2)}),\ (\forall N \in \mathbb{N}, f_{N} = \operatorname{exch}^{(N)}_{\mu_{\operatorname{toNNReal}(\operatorname{flipValue}(f,2))}}),\ \operatorname{flipValue}(f,3) = \operatorname{flipValue}(f,2) \cdot (1 - \operatorname{flipValue}(f,2))]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.tfae_compositional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five conditions on a consistent family are equivalent. It is pair replaceable. It is compositional. It is the two-cell rule with parameter epsilon, iterated over the cells. It consists of the readings of the two-point law mu_epsilon, which has the mass epsilon/(1 + epsilon) at 1 and the mass 1/(1 + epsilon) at -epsilon. Its value at three flipped cells is epsilon (1 - epsilon). The two-point law is defined for a nonnegative real parameter, and toNNReal(epsilon) = epsilon because epsilon >= 0.

The last and the third condition are equivalent by the preceding theorem. The third and the fourth are equivalent because the readings of the two-point law are the iterated rule. The iterated rule is compositional with the two-cell rule as operation: the fold over two blocks is the rule applied to the folds over the blocks. A compositional family is pair replaceable, since the reading of 2 + N cells depends on the first two cells only through their reading.

For the step from the first condition to the last, choose unit quaternions u and v with the single-cell reading k(u, v) = epsilon. They exist because the single-cell reading takes every value in [0, 1]. Two flipped cells have the reading epsilon. A cell that reads u against v together with a cell that is held equal has the reading epsilon as well. Add one flipped cell to both. The first configuration has the value m_3. In the second the equal cell can be removed, and the two remaining cells have the single-cell readings epsilon and 0. The two-cell member is the two-cell rule of the single-cell readings, so the value is epsilon (1 - epsilon). Only the case N = 1 of pair replacement is used.

Example with epsilon = 1/2, checked by hand and not part of the formal statement. The law with mass 1/2 at 0 and 1/4 at each of -1 and 1 has the values 1, 0, 1/2, 0 at 0, 1, 2, 3 flipped cells. Since 0 is not 1/4, its family is not compositional: no operation gives all readings of two blocks from the readings of the blocks.

**Theorem 1.7 (The operation is the two-cell rule).**

$$\operatorname{IsConsistentFamily}(f) \implies \forall F:\mathbb{R} \to \mathbb{R} \to \mathbb{R}, \ (\forall N, M \in \mathbb{N}, \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \forall u, v:\operatorname{Fin} M \to \operatorname{unitary}(\mathbb{H}), \ f_{N + M}(\operatorname{append}(x,u),\operatorname{append}(y,v)) = F(f_{N}(x,y),f_{M}(u,v))) \implies\ \forall a, b \in [0, 1], F(a,b) = \operatorname{twoCellRule}(\operatorname{flipValue}(f,2), a, b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.operation_eq_twoCellRule` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If F gives the reading of two blocks of cells of a consistent family from the readings of the blocks, then F(a, b) = a b + epsilon (1 - a)(1 - b) for all a and b in [0, 1]. Choose one cell with the single-cell reading a and one cell with the single-cell reading b. The equation for F with N = M = 1 says that the two-cell member at these cells is F(a, b), and the two-cell member is the two-cell rule of the single-cell readings.

The restriction to [0, 1] is necessary. The family is then the iterated rule with 0 <= epsilon <= 1, whose readings all lie in [0, 1], so F can have any values outside [0, 1]^2. This remark is checked by hand and not part of the formal statement.

**Theorem 1.8 (All values at three flipped cells).**

$$\forall \varepsilon \in \mathbb{R},\ \{t \in \mathbb{R} \mid \exists f, \operatorname{IsConsistentFamily}(f) \land \operatorname{flipValue}(f,2) = \varepsilon \land \operatorname{flipValue}(f,3) = t\} = [-(\varepsilon \cdot (1 - \varepsilon)), \varepsilon \cdot (1 - \varepsilon)]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real epsilon the consistent families with the value epsilon at two flipped cells take at three flipped cells exactly the values between -epsilon (1 - epsilon) and epsilon (1 - epsilon). The two bounds above show that no other value occurs.

Let 0 <= epsilon <= 1. The upper end is the value of the iterated two-cell rule with parameter epsilon. The lower end is the value of the family that belongs to the reflected measure of this rule. A convex combination of two consistent families is a consistent family, and its values at flipped cells are the convex combinations of the two values. So the set of values is convex and contains the interval between its ends.

For epsilon outside [0, 1] both sides are empty, because m_2 lies in [0, 1] for every consistent family and epsilon (1 - epsilon) < 0 puts the lower end above the upper end.

**Theorem 1.9 (All values at three flipped cells of nonnegative families).**

$$\forall \varepsilon \in \mathbb{R},\ \{t \in \mathbb{R} \mid \exists f, \operatorname{IsConsistentFamily}(f) \land (\forall N \in \mathbb{N}, \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), 0 \le f_{N}(x,y)) \land \operatorname{flipValue}(f,2) = \varepsilon \land \operatorname{flipValue}(f,3) = t\} = [0, \varepsilon \cdot (1 - \varepsilon)]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_range_of_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here all members of the family are nonnegative, for every number of cells. For every real epsilon the values at three flipped cells are then exactly the numbers between 0 and epsilon (1 - epsilon). The lower bound is the nonnegativity of f_3, and the upper bound holds for every consistent family.

Let 0 <= epsilon <= 1. The upper end is the value of the iterated rule with parameter epsilon. This family is nonnegative because the two-cell rule maps [0, 1]^2 into [0, 1]. The lower end is the value of 1 - epsilon times the iterated rule with parameter 0 plus epsilon times the iterated rule with parameter 1. Convex combinations keep the families consistent and nonnegative, so all values between the ends occur.

For epsilon outside [0, 1] both sides are empty, because m_2 lies in [0, 1] for every consistent family and epsilon (1 - epsilon) < 0.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.IsCompositional`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.IsPairReplaceable`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_range`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.flipValue_three_range_of_nonneg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.neg_le_flipValue_three`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.operation_eq_twoCellRule`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingComposition.tfae_compositional`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers](ExchangeableReadingFamilyMembers.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingRange](MarginalReadingRange.md)
