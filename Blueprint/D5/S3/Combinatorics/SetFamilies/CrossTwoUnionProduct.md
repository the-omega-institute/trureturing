# Cross two-union families

## Abstract

A sharp product bound for three cross two-union families.

The ground set is Fin n. Each family is a finite collection of subsets of Fin n. The predicate crossTwoUnion requires every transversal union to miss at least two points. For ground sets with fewer than two points at least one of the three families is empty. The bound L(n) is zero in that case and is the cube of 2 to the power n minus 2 otherwise.

**Theorem 1.1 (Sharp product bound and equality).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; \forall G \in Family\left(n\right),\; \forall H \in Family\left(n\right),\; (crossTwoUnion\left(F, G, H\right)) \implies \lvert F \rvert \cdot \lvert G \rvert \cdot \lvert H \rvert \le L\left(n\right) \land (\lvert F \rvert \cdot \lvert G \rvert \cdot \lvert H \rvert = L\left(n\right) \iff n < 2 \lor \exists Z \in SubsetOfFin\left(n\right),\; \lvert Z \rvert = n - 2 \land F = powerset\left(Z\right) \land G = powerset\left(Z\right) \land H = powerset\left(Z\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct.exact_product_bound` (`✓ std3`). ∎

*Citation.* Peter Frankl (1991). *Multiply-Intersecting Families*. DOI: [10.1016/0095-8956(91)90075-U](https://doi.org/10.1016/0095-8956(91)90075-U). URL: <https://www.renyi.hu/~pfrankl/1991-1.pdf>.

*Commentary.*

Shift each family to the right. Shifts preserve the number of members of each size and the cross-union hypothesis. For the shifted families, Hall's theorem supplies a matching of labeled occupied positions if no prefix has sufficient deficit. Moving the matched positions right would cover a suffix too large for the hypothesis.

The prefix inequality bounds a finite walk whose steps are +1 on omitted positions and -2 on occupied positions. This gives the product estimate for large deficits. For small deficits, split each family by its first coordinate. The bounds for the resulting slices combine by induction on n.

When n is at least two, equality supplies a member of size n-2 in each original family. The cross-union hypothesis forces these three members to coincide, and every member of each family is contained in that common set. The product of cardinalities then forces all three families to be its full powerset.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct.exact_product_bound`
