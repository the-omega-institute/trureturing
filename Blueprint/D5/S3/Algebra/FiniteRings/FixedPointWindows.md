# Coordinatewise Affine Maps with a Fixed Point in a Window

## Abstract

The number of coordinatewise affine maps over a finite field with a fixed point in a given set of points depends only on the sizes of the shadows of that set on the sets of axes.

**Theorem 1.1 (Count by shadows).**

$$\begin{aligned}\forall K\text{ finite field},\ q=\lvert K\rvert,\ \forall I\text{ finite},\ \forall W\subseteq K^{I}:\\\left\lvert \{(a_{i},b_{i})_{i\in I}\in (K\times K)^{I} \mid \exists x\in W,\ \forall i\in I,\ a_{i}x_{i}+b_{i}=x_{i}\}\right\rvert=\\\sum_{J\subseteq I} (q-1)^{\lvert J\rvert} \left\lvert \{x\rvert_{J} \mid x\in W\}\right\rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/FixedPointWindows.card_fixedPoint_in_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A family (a, b) of pairs acts on points x with one coordinate for each axis i in I by sending x to the point with coordinates aᵢxᵢ + bᵢ. Slopes zero and one are allowed. The window W is any set of points, and its shadow on a set J of axes is the set of restrictions to J of the points of W. The shadow on the empty set of axes has one element if W is nonempty and none if W is empty.

Let a map have a fixed point x in W, and let J be the set of axes with slope different from one. On an axis outside J the equation xᵢ + bᵢ = xᵢ gives bᵢ = 0, so the map is the identity there. On an axis in J the fixed value is unique, and bᵢ = (1 - aᵢ)xᵢ. The map is therefore determined by J, the slopes on J and the restriction of x to J, which lies in the shadow of W on J. Conversely, every set J, every choice of slopes other than one on J and every point of the shadow arise: extend the point to an element of W, which the resulting map fixes. There are (q - 1)^|J| choices of slopes for each J.

When W is the set of all points, the shadow on J has q^|J| elements and the sum is (q(q - 1) + 1)^|I|, the size of the family of all coordinatewise affine maps with a fixed point.

For a box with nonempty sides Sᵢ the sum equals the product over i in I of |Sᵢ|(q - 1) + 1, a remark that is not part of the Lean statement.

The field enters through the fact that a - 1 is invertible for every a different from one. For a finite nontrivial ring with q elements, one axis and W the set of all points, the formula holds exactly when every nonzero element is a unit: slope a allows as many values of b as there are multiples (1 - a)x, and all q values occur only if 1 - a is a unit. Over the integers modulo 4 the formula would give 1 + 3·4 = 13, while only 11 maps have a fixed point, because slope 3 allows only the two even values of b. This remark is not part of the Lean statement.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointWindows.card_fixedPoint_in_window`
- Dependency: [D5/S3/Algebra/AxiswiseAffineIdempotents](../AxiswiseAffineIdempotents.md)
