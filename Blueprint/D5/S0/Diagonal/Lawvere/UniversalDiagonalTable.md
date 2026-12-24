# A Universal Diagonal Table

## Abstract

One table catches every self-map with a fixed point exactly when its codes surject onto those maps.

A table assigns to each code p in A a row, which is a function from A to B. The diagonal of the table sends a to T(a, a), the value of row a at its own code. A row p catches a self-map s of B when it equals s applied to the diagonal: T(p, a) = s(T(a, a)) for every a. Evaluating at a = p shows that a caught self-map has a fixed point, which is Lawvere's observation. The results below answer the converse question of when a single table catches all self-maps with a fixed point.

The universe levels u and v are arbitrary and independent. Application is curried, so T(p, a) means T p a. The notation card(B) is the natural number Nat.card B, and ecard(A) is ENat.card A, the number of elements of A when A is finite and infinity otherwise. The subtraction takes place in the natural numbers, where the subtracted term never exceeds the first.

**Theorem 1.1 (A universal table exists exactly when the codes surject onto the maps with a fixed point).**

$$\forall A \in \mathrm{Type}_{u}, B \in \mathrm{Type}_{v},\; (\exists T \in A \to \left(A \to B\right),\; \forall s \in B \to B,\; (\exists y \in B,\; \operatorname{s}\left(y\right) = y) \Rightarrow \left(\exists p \in A,\; \forall a \in A,\; \operatorname{T}\left(p, a\right) = \operatorname{s}\left(\operatorname{T}\left(a, a\right)\right)\right)) \Leftrightarrow (\exists f: A \to \{s: B \to B \mid \exists y \in B,\; \operatorname{s}\left(y\right) = y\}, \operatorname{Surjective}\left(f\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Diagonal/Lawvere/UniversalDiagonalTable.exists_universal_table_iff_surjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the table catches every self-map with a fixed point. The constant map with value y has a fixed point, and a row p that catches it satisfies T(p, p) = y. The diagonal therefore takes every value in B. Two self-maps caught by the same row agree on the diagonal, hence everywhere. Sending each row to the unique self-map it catches, or to the identity if it catches none, is the required surjection.

Conversely, let f be a surjection onto the self-maps with a fixed point and choose a fixed point d(a) of each f(a). Put T(p, a) = f(p)(d(a)). The diagonal value at a is d(a), so row p is f(p) applied to the diagonal.

Nothing is assumed about A or B. If B is empty, both sides hold for empty A and both fail for nonempty A. If A is empty and B is not, both sides fail.

**Theorem 1.2 (The least number of codes).**

$$\forall A \in \mathrm{Type}_{u}, B \in \mathrm{Type}_{v},\; \left(\operatorname{Finite}\left(B\right) \land \operatorname{Nonempty}\left(B\right)\right) \Rightarrow ((\exists T \in A \to \left(A \to B\right),\; \forall s \in B \to B,\; (\exists y \in B,\; \operatorname{s}\left(y\right) = y) \Rightarrow \left(\exists p \in A,\; \forall a \in A,\; \operatorname{T}\left(p, a\right) = \operatorname{s}\left(\operatorname{T}\left(a, a\right)\right)\right)) \Leftrightarrow \operatorname{card}\left(B\right)^{\operatorname{card}\left(B\right)} - (\operatorname{card}\left(B\right) - 1)^{\operatorname{card}\left(B\right)} \le \operatorname{ecard}\left(A\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Diagonal/Lawvere/UniversalDiagonalTable.exists_universal_table_iff_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write b for the number of elements of B. A self-map without a fixed point chooses, for each point y, a value different from y, so there are (b - 1) to the power b of them among the b to the power b self-maps. The complement is the number of self-maps with a fixed point. This count is standard. A surjection from A onto this finite nonempty set exists exactly when A has at least as many elements.

The hypothesis that B is nonempty is needed. For empty B the left side of the inequality is zero, while a nonempty A admits no table with values in B.

## References

- Truth anchor: `D5/S0/Diagonal/Lawvere/UniversalDiagonalTable.exists_universal_table_iff_card_le`
- Truth anchor: `D5/S0/Diagonal/Lawvere/UniversalDiagonalTable.exists_universal_table_iff_surjection`
- Dependency: [D5/S0/Diagonal/EscapeCount](../EscapeCount.md)
