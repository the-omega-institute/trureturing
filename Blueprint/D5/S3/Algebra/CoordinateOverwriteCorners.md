# Opposite Coordinate Overwrites and Four-Corner Recovery

## Abstract

Describe the four evaluations of two opposite coordinate overwrite compositions, recover an omitted corner, and count all separating ordered pairs.

A coordinate can be retained or assigned a constant from its own alphabet. On each coordinate the opposite compositions agree when at least one instruction retains it, or when both write the same value. If both write different values, the outer operation wins. This is the coordinate class arising from the axiswise affine idempotent classification over a field. The statements below only require the retain-or-write form and admit arbitrary different alphabet types on different coordinates.

**Definition 1.1 (Coordinate instructions).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.Overwrite`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.Overwrite` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A family of optional values, with no value meaning retention and a supplied value meaning a constant assignment.

**Definition 1.2 (Evaluation).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.eval`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.eval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each coordinate, take the assigned value when present and otherwise the input coordinate.

**Definition 1.3 (The two-input output rectangle).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.corner`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.corner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first Boolean tag selects the order of composition and the second selects the input. The tags false and true on the first coordinate mean P after Q and Q after P respectively.

**Definition 1.4 (Order witness).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.conflict`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.conflict` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both instructions are constant assignments and the two assigned values differ.

**Definition 1.5 (Input witness).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.inputWitness`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.inputWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both instructions retain the coordinate and the two inputs have different values there.

**Theorem 1.6 (Exact collision criterion).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.corner_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CoordinateOverwriteCorners.corner_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two tagged outputs are equal exactly when their order tags agree or there is no order witness, and their input tags agree or there is no input witness.

At each coordinate the output either depends only on the chosen input, only on the order, or is constant over the four corners. The local equality is the conjunction of the two corresponding tag conditions. Equality of the entire output is equality at every coordinate.

**Theorem 1.7 (Four distinct outputs).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.injective_corner_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CoordinateOverwriteCorners.injective_corner_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All four outputs are distinct exactly when an input witness and an order witness both exist. Their coordinates must differ because the first retains and the second writes.

With both witnesses, equality of outputs forces equality of both tags. Without an input witness, the two inputs give identical outputs in a fixed order. Without an order witness, the two orders give identical outputs on a fixed input.

**Definition 1.8 (Ternary completion).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.complete`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.complete` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Return the third value if the first two agree. If the first and third agree return the second. In the remaining case return the first.

**Theorem 1.9 (Any missing corner).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.complete_corner`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CoordinateOverwriteCorners.complete_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any choice of omitted order and input tags, the ternary rule applied coordinatewise to the other three outputs recovers the omitted output, even for degenerate rectangles. The rule needs decidable equality only on the coordinate being evaluated.

At a coordinate all four values agree, or their values occur in equal pairs determined by just one of the two tags. If the values are different, among the three retained values two coincide and the remaining one equals the omitted value.

**Theorem 1.10 (Faithfulness of instructions).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.eval_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CoordinateOverwriteCorners.eval_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each coordinate alphabet has at least two values, an overwrite instruction is determined by its map on the product.

Vary one input coordinate while holding an arbitrary common background fixed. Retention distinguishes two values whereas a constant assignment does not. Equal constant actions have equal assigned values. In a singleton alphabet retention and writing its unique value have the same action.

**Definition 1.11 (Separating ordered pairs).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.separatingPairs`

*Formalization.* `D5/S3/Algebra/CoordinateOverwriteCorners.separatingPairs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In a finite product of finite alphabets, take the finite set of ordered instruction pairs whose four tagged outputs are pairwise distinct.

**Theorem 1.12 (Exact product count).**

Lean statement: `D5/S3/Algebra/CoordinateOverwriteCorners.card_separatingPairs`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CoordinateOverwriteCorners.card_separatingPairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On coordinate i let q_i be its alphabet size, L_i be (q_i+1)^2, M_i be 1+3q_i, and let epsilon_i be one when the two input coordinates differ and zero otherwise. The count is the product of L_i minus the product of L_i-epsilon_i, then minus the difference of the product of M_i and the product of M_i-epsilon_i. This grouped subtraction is valid over natural numbers. If every coordinate alphabet is nontrivial, faithfulness makes the count also the number of distinct ordered pairs of maps. For a uniform alphabet of q values on n coordinates and Hamming distance h, the resulting products are L^n, (L-1)^h L^(n-h), M^n and (M-1)^h M^(n-h).

There are L_i ordered local pairs. The local pairs with no conflict are in bijection with the pair of two retaining instructions together with three copies of the alphabet, for the two possible single writes and the equal double write. Removing the unique double retention pair on coordinates where the inputs differ eliminates every input witness. Each missing-witness event and their intersection thus factor into coordinate products. Subtract their union using finite-set inclusion-exclusion and the four-output criterion.

## References

- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.Overwrite`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.card_separatingPairs`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.complete`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.complete_corner`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.conflict`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.corner`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.corner_eq_iff`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.eval`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.eval_injective`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.injective_corner_iff`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.inputWitness`
- Truth anchor: `D5/S3/Algebra/CoordinateOverwriteCorners.separatingPairs`
