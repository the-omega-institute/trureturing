# Arrays of differences of one family

## Abstract

A square array over a commutative ring consists of the differences of a family exactly when it adds along three indices, and the family is unique up to a shift.

Let R be a commutative ring and I an index set with one chosen element. Families and arrays with entries in R are indexed by I and by pairs from I. A complex array W is given by its real part a and its imaginary part b.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Which arrays consist of differences).**

$${(\forall v, {(\forall j, k, l, \operatorname{v}\left(j, k\right) + \operatorname{v}\left(k, l\right) = \operatorname{v}\left(j, l\right))} \Leftrightarrow {(\exists s, {(\forall j, k, \operatorname{v}\left(j, k\right) = \operatorname{s}\left(j\right) - \operatorname{s}\left(k\right))})})} \land {(\forall s, t, {(\forall j, k, \operatorname{s}\left(j\right) - \operatorname{s}\left(k\right) = \operatorname{t}\left(j\right) - \operatorname{t}\left(k\right))} \Rightarrow {(\exists c, {(\forall j, \operatorname{s}\left(j\right) = \operatorname{t}\left(j\right) + c)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/DifferenceArrays.array_of_differences_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index set may be infinite.

These are Omega.DifferenceArray.exists_differences_iff and differences_unique.

**Theorem 1.2 (Arrays of reciprocals).**

$${(\forall a, b, c, h, c \cdot h = 1 \Rightarrow \left(\left({(\forall j, k, \operatorname{a}\left(j, k\right) = 1)} \land {(\forall j, k, l, \operatorname{a}\left(j, k\right) + \operatorname{a}\left(k, l\right) - \operatorname{a}\left(j, l\right) = 1 \land \operatorname{b}\left(j, k\right) + \operatorname{b}\left(k, l\right) - \operatorname{b}\left(j, l\right) = 0)}\right) \Leftrightarrow {(\exists s, {(\forall j, k, \operatorname{a}\left(j, k\right) = 1 \land \operatorname{b}\left(j, k\right) = -\left(c \cdot \left(\operatorname{s}\left(j\right) - \operatorname{s}\left(k\right)\right)\right))})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/DifferenceArrays.reciprocal_array_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real numbers and c = 1/r with r > 0 these are the entrywise reciprocals of the matrices with the entries r/(r - i(s(j) - s(k))).

This is Omega.DifferenceArray.exists_family_iff_of_parts.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/DifferenceArrays.array_of_differences_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/DifferenceArrays.reciprocal_array_iff`
