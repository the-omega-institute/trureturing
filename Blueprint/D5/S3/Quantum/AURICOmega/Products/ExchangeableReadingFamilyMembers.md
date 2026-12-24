# What the two-cell member of a consistent family decides

## Abstract

In a consistent family of marginal readings the value epsilon at two flipped cells lies in [0, 1]. It decides when a member is the product or the tensor reading, when the two-cell member determines the member of N cells, and the least feature dimension of every member with N >= 1.

**Theorem 1.1 (The value at two flipped cells lies between zero and one).**

$$\operatorname{IsConsistentFamily}(f) \implies 0 \le \operatorname{flipValue}(f,2) \land \operatorname{flipValue}(f,2) \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.flipValue_two_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On this page f is a consistent family, f_N is its member of N cells, and epsilon = flipValue(f, 2) is the value of f_2 when both cells are flipped. By the module on consistent families of marginal readings, f consists of the readings of a probability measure mu on [-1, 1] with mean zero and of no other measure on the real line, and flipValue(f, k) is the k-th moment of mu. So epsilon is the integral of q^2, which lies between 0 and 1 because 0 <= q^2 <= 1 on [-1, 1].

**Theorem 1.2 (When a member is the product reading).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, (f_{N} = \operatorname{productReading}_{N} \iff N \le 1 \lor \operatorname{flipValue}(f,2) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_eq_productReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product reading is the product of the single-cell readings k(x_a, y_a). The member of N cells is the product reading exactly when N <= 1 or epsilon = 0. If the integral of q^2 is zero, then mu is the point mass at 0, and its readings are the product readings. For N <= 1 the equality holds for every consistent family and says nothing about epsilon: f_0 is the constant one and f_1 is the single-cell reading.

**Theorem 1.3 (When a member is the tensor reading).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, (f_{N} = \operatorname{tensorReading}_{N} \iff N \le 1 \lor \operatorname{flipValue}(f,2) = 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_eq_tensorReading_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tensor reading is (1 + product of the overlaps inner(x_a, y_a))/2. The member of N cells is the tensor reading exactly when N <= 1 or epsilon = 1. The integral of 1 - q^2 is zero exactly when mu gives no mass to the open interval (-1, 1). Then mean zero forces mass 1/2 at -1 and at 1, and this law gives the tensor reading. For N <= 1 the product reading, the tensor reading and the member are the same function for every family.

**Theorem 1.4 (When the two-cell member determines the member of N cells).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, \operatorname{TFAE} [(\forall g, \operatorname{IsConsistentFamily}(g) \implies g_{2} = f_{2} \implies g_{N} = f_{N}),\ (\forall g, \operatorname{IsConsistentFamily}(g) \implies (\forall M \in \mathbb{N}, \forall x, y:\operatorname{Fin} M \to \operatorname{unitary}(\mathbb{H}), 0 \le g_{M}(x,y)) \implies g_{2} = f_{2} \implies g_{N} = f_{N}),\ (N \le 2 \lor \operatorname{flipValue}(f,2) = 0 \lor \operatorname{flipValue}(f,2) = 1)]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.tfae_determined_by_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three conditions are equivalent. First, every consistent family g with the two-cell member of f has the same member of N cells as f. Second, the same holds for every such g whose members are nonnegative for every number of cells; f itself need not be nonnegative. Third, N <= 2, epsilon = 0 or epsilon = 1.

The first condition implies the second because fewer families are compared. For the step from the third to the first, the members of N cells of two families agree exactly when their values at up to N flipped cells agree. The values at 0 and 1 flipped cells are always 1 and 0, so for N <= 2 only epsilon matters. For epsilon = 0 and epsilon = 1 all members are product or tensor readings by the two preceding theorems.

For the step from the second to the third, let 0 < epsilon < 1 and N >= 3. Two nonnegative families have the two-cell member of f and differ at three flipped cells, so at least one of them has a member of N cells different from f_N. The first is the two-cell rule F_epsilon(a, b) = a b + epsilon (1 - a)(1 - b), iterated over the cells. Its value at k flipped cells is (epsilon + (-epsilon)^k)/(1 + epsilon), which is epsilon for k = 2 and epsilon (1 - epsilon) > 0 for k = 3. The second is 1 - epsilon times the product reading plus epsilon times the tensor reading. Its values are epsilon for k = 2 and 0 for k = 3. A member of a consistent family is nonnegative when its values at flip configurations are, and (epsilon + (-epsilon)^k)/(1 + epsilon) >= 0. The product and the tensor reading are the cases epsilon = 0 and epsilon = 1 of the iterated rule, so their mixture is nonnegative as well.

Example with epsilon = 1/2, checked by hand and not part of the formal statement. The iterated rule is the family of the law with mass 1/3 at 1 and 2/3 at -1/2, and it has the values 1, 0, 1/2, 1/4 at 0, 1, 2, 3 flipped cells. The mixture is the family of the law with mass 1/2 at 0 and 1/4 at each of -1 and 1, and its values are 1, 0, 1/2, 0. The two families have the same members of at most two cells and different members of three cells.

**Theorem 1.5 (Least feature dimension of a member).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, 1 \le N \implies\ \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), f_{N}(x,y) = \langle \varphi(x), \varphi(y) \rangle\}\ \operatorname{ite}(\operatorname{flipValue}(f,2) = 1, 1 + 4^{N}, 5^{N})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_least_feature_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A feature map of a reading into dimension r is a map phi into the Euclidean space R^r with inner(phi(x), phi(y)) equal to the reading at (x, y). For N >= 1 the least dimension for the member of N cells is 1 + 4^N if epsilon = 1 and 5^N otherwise. This is the rank theorem of the module on feature rank and named members of the mixtures, with the condition on the mass in (-1, 1) replaced by epsilon = 1.

The hypothesis N >= 1 is necessary. The member of zero cells is the constant one, with least dimension 1, while the formula gives 2 for epsilon = 1. For N = 1 both cases give 5. For N = 2 the dimensions are 17 for epsilon = 1 and 25 otherwise, and for N = 3 they are 65 and 125. The case N = 0 and these numbers are checked by hand and not part of the formal statement.

**Theorem 1.6 (From three cells on, another reading needs fewer dimensions).**

$$\forall N \in \mathbb{N}, 3 \le N \implies\ \exists \kappa, \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), 0 \le \kappa(x,y)) \land\ \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle\}\ (17 + 2 \cdot 4^{N - 1}) \land\ \forall f, \operatorname{IsConsistentFamily}(f) \implies \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), f_{N}(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 17 + 2 \cdot 4^{N - 1} < r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.exists_marginalReading_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every N >= 3 there is a nonnegative marginal reading of N cells whose least feature dimension is exactly 17 + 2 * 4^(N-1), and every feature map of the member of N cells of any consistent family has a larger dimension. One reading serves for all families. The statement does not say that this dimension is the least one among all nonnegative marginal readings of N cells.

The reading comes from the linear code with the four sets: empty set, all cells but the first, all cells but the last, and the first and the last cell. Every cell lies in one of them, so the mixture with weight 1/4 on each set is a marginal reading. Its values at flip configurations are 0 or 1, so it is nonnegative. Its least feature dimension is the sum of 4^|S| over the four sets, 1 + 16 + 2 * 4^(N-1), which is smaller than 1 + 4^N and than 5^N for N >= 3.

For N = 3 the sets are the empty set, {2, 3}, {1, 2} and {1, 3}. With the overlaps o_1, o_2, o_3 of the cells, the reading is (1 + o_2 o_3 + o_1 o_2 + o_1 o_3)/4, of least dimension 1 + 16 + 16 + 16 = 17 + 2 * 16 = 49. The tensor reading of three cells needs 65 dimensions, and the member of three cells of every family with epsilon different from 1 needs 125. These numbers are checked by hand and not part of the formal statement.

**Theorem 1.7 (When a member has the least dimension among nonnegative marginal readings).**

$$\operatorname{IsConsistentFamily}(f) \implies\ \forall N \in \mathbb{N}, (N \le 2 \implies \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), 0 \le f_{N}(x,y)) \land\ [(\forall \kappa, \operatorname{IsMarginalReading}(\kappa) \implies (\forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r}, (\forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies\ \exists s \le r, \exists \psi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{s}, \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}), f_{N}(x,y) = \langle \psi(x), \psi(y) \rangle) \iff\ N = 1 \lor (N = 2 \land \operatorname{flipValue}(f,2) = 1)]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_least_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first part says that the members of at most two cells are nonnegative. Their values at 0, 1 and 2 flipped cells are 1, 0 and epsilon, and none of them is negative. A member of three cells can be negative: the law with mass 1/3 at -1 and 2/3 at 1/2 gives the value -1/4 at three flipped cells, which is checked by hand and not part of the formal statement.

The second part compares the member of N cells with all nonnegative marginal readings of N cells. In every dimension r in which one of them has a feature map, the member has a feature map into some dimension s <= r, exactly when N = 1, or N = 2 and epsilon = 1.

The condition is N = 1 and not N <= 1. With zero cells a marginal reading need not have the value one, because the condition on single cells is empty. The zero reading is then a nonnegative marginal reading with a feature map into dimension 0, while the member is the constant one and has none.

For N = 1 the lower bound 1 + 2^(N-1) rankFactor(N) of the module on the rank bound is 5, which is the dimension of the member. For N = 2 the bound is 17. It is attained by the tensor reading, which is the member for epsilon = 1; for every other epsilon the member needs 25 dimensions. For N >= 3 the preceding theorem gives a nonnegative marginal reading with a feature map of smaller dimension than any feature map of the member.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.exists_marginalReading_rank_lt`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.flipValue_two_bounds`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_eq_productReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_eq_tensorReading_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_least_feature_rank`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.member_least_rank_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilyMembers.tfae_determined_by_two`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingFamilies](ExchangeableReadingFamilies.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers](ExchangeableReadingMembers.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes](MarginalReadingSimplexCodes.md)
