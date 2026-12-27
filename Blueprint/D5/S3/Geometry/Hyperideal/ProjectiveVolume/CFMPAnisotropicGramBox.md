# Anisotropic Gram determinant minimum

## Abstract

Exact anisotropic downward Gram boxes in the actual original six-cosh coordinate order.

The six nonnegative excess coordinates a,b,c,d,e,f are ordered 12,13,14,34,24,23. Delta is the negative determinant of the actual OriginalCosineDeterminantInterface.gram. pairValue(a,d)=(a+2)(d+2)(4-ad); boxFloor is the minimum of 16 and the three opposite-pair endpoint values. The protected GramDomainContraction radial expansion is related prior algebra.

**Theorem 1.1 (Exact grouped determinant identity).**

$$\forall a \in Real, b \in Real, c \in Real, d \in Real, e \in Real, f \in Real,\; delta\left(1 + a, 1 + b, 1 + c, 1 + d, 1 + e, 1 + f\right) = grouped\left(a \cdot d, b \cdot e, c \cdot f, a + d, b + e, c + f, a \cdot b \cdot f + a \cdot c \cdot e + b \cdot c \cdot d + d \cdot e \cdot f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.delta_grouped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the actual four-by-four Gram determinant by its first row, then regroup all six excess coordinates into opposite-pair products, their side sums, and the four triangle monomials.

**Theorem 1.2 (Exact lower bound throughout an anisotropic box).**

$$\forall a \in Real, b \in Real, c \in Real, d \in Real, e \in Real, f \in Real, A \in Real, B \in Real, C \in Real, D \in Real, E \in Real, F \in Real,\; \left(\left(\left(\left(\left(\left(\left(\left(\left(\left(\left(0 \le a \land 0 \le b\right) \land 0 \le c\right) \land 0 \le d\right) \land 0 \le e\right) \land 0 \le f\right) \land a \le A\right) \land b \le B\right) \land c \le C\right) \land d \le D\right) \land e \le E\right) \land f \le F\right) \Rightarrow boxFloor\left(A, B, C, D, E, F\right) \le delta\left(1 + a, 1 + b, 1 + c, 1 + d, 1 + e, 1 + f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.delta_anisotropic_box_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a maximal opposite product p. For each other pair product q and sum T, its contribution (8-2q)T-q squared plus the existing mixed 2pT+2pq equals 8T+2(p-q)T+q squared+2(p-q)q, nonnegative without a cap-product premise. Separate concavity of the isolated pair polynomial reduces to its four corners, giving the exact stated box floor for arbitrary nonnegative ceilings.

**Theorem 1.3 (The stated floor is attained in the closed box).**

$$\forall A \in Real, B \in Real, C \in Real, D \in Real, E \in Real, F \in Real,\; \left(\left(\left(\left(\left(0 \le A \land 0 \le B\right) \land 0 \le C\right) \land 0 \le D\right) \land 0 \le E\right) \land 0 \le F\right) \Rightarrow \left(\exists a \in Real, b \in Real, c \in Real, d \in Real, e \in Real, f \in Real,\; \left(\left(\left(\left(\left(\left(0 \le a \land a \le A\right) \land \left(0 \le b \land b \le B\right)\right) \land \left(0 \le c \land c \le C\right)\right) \land \left(0 \le d \land d \le D\right)\right) \land \left(0 \le e \land e \le E\right)\right) \land \left(0 \le f \land f \le F\right)\right) \land delta\left(1 + a, 1 + b, 1 + c, 1 + d, 1 + e, 1 + f\right) = boxFloor\left(A, B, C, D, E, F\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.box_floor_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the all-zero excess corner the determinant reading is sixteen; at each isolated opposite upper endpoint it is the respective pairValue. Whichever of these four numbers is smallest supplies an allowed corner.

**Theorem 1.4 (Strict positive determinant on the whole box exactly when the three cap products are strictly below four).**

$$\forall A \in Real, B \in Real, C \in Real, D \in Real, E \in Real, F \in Real,\; \left(\left(\left(\left(\left(0 \le A \land 0 \le B\right) \land 0 \le C\right) \land 0 \le D\right) \land 0 \le E\right) \land 0 \le F\right) \Rightarrow \left(\left(\forall a \in Real, b \in Real, c \in Real, d \in Real, e \in Real, f \in Real,\; \left(\left(\left(\left(\left(\left(0 \le a \land a \le A\right) \land \left(0 \le b \land b \le B\right)\right) \land \left(0 \le c \land c \le C\right)\right) \land \left(0 \le d \land d \le D\right)\right) \land \left(0 \le e \land e \le E\right)\right) \land \left(0 \le f \land f \le F\right)\right) \Rightarrow 0 < delta\left(1 + a, 1 + b, 1 + c, 1 + d, 1 + e, 1 + f\right)\right) \Leftrightarrow \left(\left(A \cdot D < 4 \land B \cdot E < 4\right) \land C \cdot F < 4\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.anisotropic_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For necessity evaluate each isolated opposite-cap corner. Its two positive factors times four minus the cap product have strictly positive reading. For sufficiency use the determinant lower bound from the maximal opposite-pair comparison; each of the three current opposite products is bounded by its strict cap product. This theorem classifies robust downward Gram boxes and not arbitrary ordinary pointwise metrics.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.anisotropic_box_iff`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.box_floor_attained`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.delta_anisotropic_box_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPAnisotropicGramBox.delta_grouped`
- Dependency: [D5/S3/Geometry/Hyperideal/OriginalCosineDeterminantInterface](../OriginalCosineDeterminantInterface.md)
