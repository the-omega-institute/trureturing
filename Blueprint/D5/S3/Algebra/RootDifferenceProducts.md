# Products of root differences and two families of close roots

## Abstract

The discriminant of two lists of roots together is the product of both discriminants and the square of the product of all differences between the lists.

For a finite list l of elements of a commutative ring let disc(l) be the product of the squared differences over all pairs of positions in l, and cross(l, m) the product of all differences between an entry of l and an entry of m. join(l, m) is the two lists together. val(l, x) = cross(x, l) is the value at x of the monic polynomial with the roots l.

For integers m and n the list first(m, n) has the entries n - m and 3n, and second(m, n) has the entries n + m and 5n. For h = m/n they are n times the roots 1 - h, 3 and 1 + h, 5. pow(k, l) is the sum of the k-th powers of the entries of l.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The discriminant of two lists together).**

$${(\forall l, m, \operatorname{disc}\left(\operatorname{join}\left(l, m\right)\right) = \operatorname{disc}\left(l\right) \cdot \operatorname{disc}\left(m\right) \cdot \operatorname{cross}\left(l, m\right)^{2} \land {(\forall x, \operatorname{val}\left(\operatorname{join}\left(l, m\right), x\right) = \operatorname{val}\left(l, x\right) \cdot \operatorname{val}\left(m, x\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/RootDifferenceProducts.discriminant_of_two_lists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entries may repeat, within a list and between the lists.

These are Omega.RootLists.discriminant_append and value_append.

**Theorem 1.2 (The product of the differences between two lists).**

$${(\forall m, n, \operatorname{cross}\left(\operatorname{first}\left(m, n\right), \operatorname{second}\left(m, n\right)\right) = -\left(4 \cdot m \cdot n \cdot \left(4 \cdot n + m\right) \cdot \left(2 \cdot n - m\right)\right) \land \left(\left(0 \le m \land 4 \cdot m \le n\right) \Rightarrow 119 \cdot m \cdot n^{2} \le 16 \cdot m \cdot \left(4 \cdot n + m\right) \cdot \left(2 \cdot n - m\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/RootDifferenceProducts.split_pair_difference_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After division by powers of n this says that the product is -4h(4 + h)(2 - h) and that its absolute value is at least 119h/4 for h between 0 and 1/4.

These are Omega.SplitPair.crossProduct_eq and crossProduct_lower.

**Theorem 1.3 (The power sums of the single lists and of both).**

$${(\forall m, n, \left(\left(\left(\left(\left(\left(\operatorname{pow}\left(1, \operatorname{first}\left(m, n\right)\right) = 4 \cdot n - m \land \operatorname{pow}\left(2, \operatorname{first}\left(m, n\right)\right) = 10 \cdot n^{2} - 2 \cdot m \cdot n + m^{2}\right) \land \operatorname{pow}\left(1, \operatorname{second}\left(m, n\right)\right) = 6 \cdot n + m\right) \land \operatorname{pow}\left(2, \operatorname{second}\left(m, n\right)\right) = 26 \cdot n^{2} + 2 \cdot m \cdot n + m^{2}\right) \land \operatorname{pow}\left(1, \operatorname{both}\left(m, n\right)\right) = 10 \cdot n\right) \land \operatorname{pow}\left(2, \operatorname{both}\left(m, n\right)\right) = 36 \cdot n^{2} + 2 \cdot m^{2}\right) \land \operatorname{pow}\left(3, \operatorname{both}\left(m, n\right)\right) = n \cdot \left(154 \cdot n^{2} + 6 \cdot m^{2}\right)\right) \land \operatorname{pow}\left(4, \operatorname{both}\left(m, n\right)\right) = 708 \cdot n^{4} + 12 \cdot m^{2} \cdot n^{2} + 2 \cdot m^{4})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/RootDifferenceProducts.split_pair_power_sums` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

both(m, n) is the join of the two lists. The power sums of the join have no term of first order in m, those of the single lists have one.

These are Omega.SplitPair.separate_powerSums and joint_powerSums.

**Theorem 1.4 (No budget separates a double root from two roots).**

$${(\forall e, z, t, \left(z^{2} - \operatorname{split}\left(e, z\right) = e^{2} \land \operatorname{split}\left(e, z + t\right) - \operatorname{split}\left(e, z\right) = \left(z + t\right)^{2} - z^{2}\right) \land \operatorname{split}\left(e, z\right) = \left(z - e\right) \cdot \left(z + e\right))} \land {(\forall b, 0 < b \Rightarrow {(\exists e, \left(0 < e \land e \cdot e \le b\right) \land e \ne -e)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/RootDifferenceProducts.double_root_within_every_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

split(e, z) = z^2 - e^2. The numbers b and e in the last clause are rational.

These are Omega.DoubleRootBudget.comparison and budget_does_not_separate.

## References

- Truth anchor: `D5/S3/Algebra/RootDifferenceProducts.discriminant_of_two_lists`
- Truth anchor: `D5/S3/Algebra/RootDifferenceProducts.double_root_within_every_budget`
- Truth anchor: `D5/S3/Algebra/RootDifferenceProducts.split_pair_difference_product`
- Truth anchor: `D5/S3/Algebra/RootDifferenceProducts.split_pair_power_sums`
