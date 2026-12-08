# Parity of layered permutation cycles

## Abstract

On a finite carrier, the row maximum forces an exit from the even layer, and the ordered return map gives odd cycle support.

**Definition 1.1 (Row and slot coordinates).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.Layers`

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.Layers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a type A, the data are natural-valued row and slot maps and a predicate for even sites. Sites with the same parity, row and slot are equal.

**Definition 1.2 (Transitions between layers).**

$$\forall A \in \operatorname{Type},\; \forall D \in \operatorname{Layers}\left(A\right),\; \forall u \in A,\; \forall v \in A,\; (\operatorname{Step}\left(D, u, v\right)) \Leftrightarrow (((((\operatorname{even}\left(D, u\right)) \land (\operatorname{even}\left(D, v\right))) \Rightarrow (((\operatorname{row}\left(D, u\right) \le \operatorname{row}\left(D, v\right)) \land (\operatorname{row}\left(D, v\right) \le \operatorname{row}\left(D, u\right) + 1)) \land (\operatorname{row}\left(D, v\right) + \operatorname{slot}\left(D, u\right) = \operatorname{row}\left(D, u\right) + \operatorname{slot}\left(D, v\right) + 1))) \land (((\operatorname{even}\left(D, u\right)) \land (\neg(\operatorname{even}\left(D, v\right)))) \Rightarrow ((\operatorname{slot}\left(D, u\right) = 0) \land ((\operatorname{row}\left(D, v\right) = \operatorname{row}\left(D, u\right)) \land (\operatorname{slot}\left(D, v\right) + 1 = \operatorname{row}\left(D, u\right)))))) \land ((((\neg(\operatorname{even}\left(D, u\right))) \land (\neg(\operatorname{even}\left(D, v\right)))) \Rightarrow (((\operatorname{row}\left(D, v\right) \le \operatorname{row}\left(D, u\right)) \land (\operatorname{row}\left(D, u\right) \le \operatorname{row}\left(D, v\right) + 1)) \land (\operatorname{slot}\left(D, v\right) + 1 = \operatorname{slot}\left(D, u\right)))) \land (((\neg(\operatorname{even}\left(D, u\right))) \land (\operatorname{even}\left(D, v\right))) \Rightarrow ((\operatorname{slot}\left(D, u\right) = 0) \land ((\operatorname{slot}\left(D, v\right) = \operatorname{row}\left(D, v\right)) \land ((\operatorname{row}\left(D, v\right) \le \operatorname{row}\left(D, u\right)) \land (\operatorname{row}\left(D, u\right) \le \operatorname{row}\left(D, v\right) + 1)))))))$$

*Formalization.* `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.Step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There are four conditions according to the parity of the endpoints. On the even layer the row can stay or rise by one while the integer difference between row and slot increases by one. On the odd layer the row can stay or fall by one while slot decreases by one. An even-to-odd step goes from slot zero to an odd site in the same row whose slot plus one equals that row. An odd-to-even step goes from slot zero to the diagonal of the same row or the previous row.

**Theorem 1.3 (A layered cycle has odd support).**

$$\forall A \in \operatorname{Type},\; (\operatorname{Fintype}\left(A\right)) \Rightarrow ((\operatorname{DecidableEq}\left(A\right)) \Rightarrow (\forall D \in \operatorname{Layers}\left(A\right),\; \forall c \in \operatorname{Perm}\left(A\right),\; (\operatorname{IsCycle}\left(c\right)) \Rightarrow ((\forall s \in A,\; (s \in \operatorname{support}\left(c\right)) \Rightarrow (\operatorname{Step}\left(D, s, c\left(s\right)\right))) \Rightarrow (\operatorname{Odd}\left(\operatorname{card}\left(\operatorname{support}\left(c\right)\right)\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.odd_card_support_of_layered_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a cycle on a finite type with decidable equality. Require the step relation at every moved point of c. The maximum row over the finite carrier bounds the integer difference between row and slot. This forces a visit to an odd site within the maximum row plus the starting slot plus one steps. The first return to the even diagonal defines a map on starting sites. Compare forward even traces and backward odd traces at common levels. The backward trace ends at a row equal to the exit level and rises by at most one per step, so its row at each level is at least that level. Disjoint traces force the return map to preserve the strict row order. It therefore fixes each start. At a start, the first return has length twice the exit level plus one, giving the support cardinality.

**Theorem 1.4 (Positive sign from the layer rules).**

$$\forall A \in \operatorname{Type},\; (\operatorname{Fintype}\left(A\right)) \Rightarrow ((\operatorname{DecidableEq}\left(A\right)) \Rightarrow (\forall D \in \operatorname{Layers}\left(A\right),\; \forall rho \in \operatorname{Perm}\left(A\right),\; \forall sigma \in \operatorname{Perm}\left(A\right),\; \forall B \in A \to \left(A \to \mathbb{Z}\right),\; (\operatorname{sign}\left(rho\right) = 1) \Rightarrow ((\forall u \in A,\; B\left(sigma\left(u\right), u\right) \ne 0) \Rightarrow ((\forall u \in A,\; \forall v \in A,\; (u \ne v) \Rightarrow ((B\left(rho\left(v\right), u\right) \ne 0) \Rightarrow (\operatorname{Step}\left(D, u, v\right)))) \Rightarrow (\operatorname{sign}\left(sigma\right) = 1)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.sign_eq_one_of_layered_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let rho and sigma be permutations of a finite type with decidable equality, and let B be integer-valued on pairs of sites. Assume rho has sign one, every B(sigma(a), a) is nonzero, and every nonloop pair u, v with B(rho(v), u) nonzero satisfies the step relation. Each cycle factor of the relative permutation inherits the step rule at its moved sites. Every such factor has odd support and sign one, so sigma has sign one.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.Layers`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.Step`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.odd_card_support_of_layered_cycle`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity.sign_eq_one_of_layered_support`
