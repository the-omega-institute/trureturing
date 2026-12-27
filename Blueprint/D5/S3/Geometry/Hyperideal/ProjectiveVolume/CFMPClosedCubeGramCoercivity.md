# Closed-cube Gram quadratic form

## Abstract

Universal sum-zero coercivity on the original six-edge cosine cube.

The scalar direction vector is (a,b,c,d) with sum zero. The six independent offsets or raw cosine coordinates use the complete edge order (12,13,14,23,24,34), all actual pairs of four vertices. The statements use these original four coordinates and retain all six mixed terms. No spectral bound is assumed.

**Theorem 1.1 (Independent bounded offsets on the sum-zero hyperplane).**

$$\forall a \in Real, b \in Real, c \in Real, d \in Real, k \in Real, p \in Real, q \in Real, r \in Real, s \in Real, t \in Real, u \in Real,\; \left(\left(\left(\left(\left(\left(\left(a + b + c + d = 0 \land 0 \le k\right) \land \left(0 \le p \land p \le k\right)\right) \land \left(0 \le q \land q \le k\right)\right) \land \left(0 \le r \land r \le k\right)\right) \land \left(0 \le s \land s \le k\right)\right) \land \left(0 \le t \land t \le k\right)\right) \land \left(0 \le u \land u \le k\right)\right) \Rightarrow \left(2 - k\right) \cdot \left(a \cdot a + b \cdot b + c \cdot c + d \cdot d\right) \le 2 \cdot \left(a \cdot a + b \cdot b + c \cdot c + d \cdot d\right) - 2 \cdot \left(p \cdot a \cdot b + q \cdot a \cdot c + r \cdot a \cdot d + s \cdot b \cdot c + t \cdot b \cdot d + u \cdot c \cdot d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity.sum_zero_gram_coercivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the 16 coordinate sign patterns is proved. Opposite-sign pair products contribute a nonpositive offset term, same-sign products are bounded using the upper offset k. For a two-plus-two partition complete the two squares of same-sign differences; for a three-plus-one partition substitute the sum-zero equation; all-same signs force each scalar to vanish. The proof expands the full quadratic expression over reals.

**Theorem 1.2 (Original Gram quadratic lower bound on sum-zero directions).**

$$\forall a \in Real, b \in Real, c \in Real, d \in Real, B \in Real, x12 \in Real, x13 \in Real, x14 \in Real, x23 \in Real, x24 \in Real, x34 \in Real,\; \left(\left(\left(\left(\left(\left(\left(a + b + c + d = 0 \land 1 \le B\right) \land \left(1 \le x12 \land x12 \le B\right)\right) \land \left(1 \le x13 \land x13 \le B\right)\right) \land \left(1 \le x14 \land x14 \le B\right)\right) \land \left(1 \le x23 \land x23 \le B\right)\right) \land \left(1 \le x24 \land x24 \le B\right)\right) \land \left(1 \le x34 \land x34 \le B\right)\right) \Rightarrow \left(3 - B\right) \cdot \left(a \cdot a + b \cdot b + c \cdot c + d \cdot d\right) \le a \cdot a + b \cdot b + c \cdot c + d \cdot d - 2 \cdot \left(x12 \cdot a \cdot b + x13 \cdot a \cdot c + x14 \cdot a \cdot d + x23 \cdot b \cdot c + x24 \cdot b \cdot d + x34 \cdot c \cdot d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity.closed_cube_gram_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put each offset equal to x_ij minus one, take k=B minus one, then substitute into the preceding theorem. The zero sum implies the unit-cosine quadratic is twice the sum of coordinate squares, by squaring that sum. This is the algebraic coercivity assertion of Lemma 2.2 in CFMP_CLOSED_CUBE_STIFFNESS_AND_TARGET_INVERSE.md, before the separate min-max and determinant/inverse spectral consequences.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity.closed_cube_gram_quadratic`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeGramCoercivity.sum_zero_gram_coercivity`
