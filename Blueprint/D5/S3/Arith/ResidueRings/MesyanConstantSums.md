# Constant sums and categories with zero morphisms

## Abstract

The category classification for the constant-nonzero-sum subclass of Mesyan's Question 36.

Use Definition 4 of Mesyan's paper, arXiv:2611.31109v1. The product of additive submonoids consists of positive finite sums of ordered products. The one-term product of two zeros supplies zero. In this subclass of Question 36, the carrier is an associative, possibly nonunital semiring and the sum of any two nonzero elements is a fixed nonzero t. `D5/L/ArithUnits/mesyan2026quantales`.

**Definition 1.1 (The category model).**

$$\forall (J: Type), [Category(J)], [HasZeroMorphisms(J)], CategoryModel(J) : Type$$

*Formalization.* `D5/S3/Arith/ResidueRings/MesyanConstantSums.CategoryModel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier adjoins two distinct elements 0 and t to the nonzero arrows of a category with zero morphisms. Addition has identity 0, and any two elements other than 0 add to t. Multiplication absorbs 0 on both sides. An element other than 0 multiplied by t on either side gives t. For nonzero arrows f and g, the product is their composite in written order when their endpoints match and the composite is nonzero. Incompatible endpoints and zero composites both give t.

For three arrows, matching intermediate endpoints reduce associativity to the category law, including when an intermediate composite is zero since composition absorbs zero morphisms. If either intermediate pair fails to match, both parenthesizations give t. Distributivity follows from the constant sum and the closure of elements other than 0 under multiplication.

**Theorem 1.2 (The unit of the category model).**

$$\forall (J: Type), [Category(J)], [HasZeroMorphisms(J)], (\forall (j: J), id(j) \neq 0) \Rightarrow t(J) \neq 0 \land (\forall (x: A(J)), \forall (y: A(J)), x \neq 0 \Rightarrow y \neq 0 \Rightarrow x + y = t(J)) \land (\exists (E: AddSubmonoid A(J)), \forall (M: AddSubmonoid A(J)), E \cdot M = M \land M \cdot E = M) \land (\forall (E: AddSubmonoid A(J)), (\forall (M: AddSubmonoid A(J)), E \cdot M = M \land M \cdot E = M) \Leftrightarrow (\forall (x: A(J)), x \in E \Leftrightarrow x = 0 \lor x = t(J) \lor (\exists (j: J), x = i(j)))) \land ((\exists (e: A(J)), \forall (x: A(J)), e \cdot x = x \land x \cdot e = x) \Leftrightarrow Subsingleton(J)) \land (IsEmpty(J) \Rightarrow \forall (x: A(J)), t(J) \cdot x = x \land x \cdot t(J) = x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/MesyanConstantSums.category_model_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zachary Mesyan (2026). *Quantales Arising From Rings*. DOI: [10.48550/arXiv.2611.31109](https://doi.org/10.48550/arXiv.2611.31109). URL: <https://arxiv.org/abs/2611.31109v1>.

*Commentary.*

Write A for the category model of J, t for its adjoined common sum, and i(j) for the model element of the nonzero identity arrow of j. The product unit contains exactly 0, t, and the i(j). To see this, apply `D5/S3/Arith/ResidueRings/MesyanCancellative.product_unit_iff_eq_cyclicPreservingMultipliers`. Testing a cyclic-preserving arrow against the identity at its source forces it to be that identity. Conversely, each identity acts on each arrow as the arrow itself or t. The two endpoint identities fix an arrow on their respective sides, and 0 and t are fixed by themselves.

A global multiplicative identity must be a cyclic-preserving multiplier and must fix every identity arrow. Distinct identity arrows multiply to t, so there can be at most one object. A sole object's identity fixes every arrow. For the empty category there are only 0 and t, and t is the multiplicative identity. Two objects with only zero morphisms and their nonzero identities give a four-element semiring with a product unit.

**Theorem 1.3 (Classification of the constant-nonzero-sum class).**

$$\forall (R: Type), [NonUnitalSemiring(R)], \forall (t: R), t \neq 0 \Rightarrow (\forall (x: R), \forall (y: R), x \neq 0 \Rightarrow y \neq 0 \Rightarrow x + y = t) \Rightarrow \forall (E: AddSubmonoid R), (\forall (M: AddSubmonoid R), E \cdot M = M \land M \cdot E = M) \Leftrightarrow (\exists (J: Type), \exists (c: Category(J)), \exists (z: HasZeroMorphisms(J)), \exists (p: RingEquiv(R, A(J, c, z))), (\forall (j: J), id(j) \neq 0) \land p(t) = t(J, c, z) \land (\forall (x: R), x \in E \Leftrightarrow p(x) = 0 \lor p(x) = t(J, c, z) \lor (\exists (j: J), p(x) = i(j))) \land ((\exists (e: R), \forall (x: R), e \cdot x = x \land x \cdot e = x) \Leftrightarrow Subsingleton(J)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/MesyanConstantSums.product_unit_iff_category` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zachary Mesyan (2026). *Quantales Arising From Rings*. DOI: [10.48550/arXiv.2611.31109](https://doi.org/10.48550/arXiv.2611.31109). URL: <https://arxiv.org/abs/2611.31109v1>.

*Commentary.*

The object type J and its hom types lie in the same universe as R. The dependent zero and identity notation uses the chosen category structure c and its zero-morphism data z. These also determine the model A(J,c,z) and its common sum t(J,c,z). Here i(j) is the arrow constructor applied to the identity of j with the proof that this identity is nonzero. The equivalence p preserves zero, addition and multiplication, and sends t to t(J,c,z).

Use `D5/S3/Arith/ResidueRings/MesyanCancellative.product_unit_iff_eq_cyclicPreservingMultipliers` to obtain local fixers from the cyclic-preserving multipliers. An additive endomorphism that is nonzero on just one nonzero input fixes t by evaluating the doubled input. The identity 2x = t then forces its value on every nonzero input to be nonzero. A fixing product for t supplies an initial nonzero product, and applying this argument to left and right multiplication allows both factors to vary. It also makes t absorbing on those factors.

The objects are the cyclic-preserving multipliers other than 0 and t. The multiples of a nonzero x are 0, x and t. Consequently, two distinct objects multiply to t in either order. Their local fixers imply their idempotence, and orthogonality and associativity give each element outside {0, t} unique left and right fixing objects. Between two objects the homs are the nonzero elements of R fixed by the two specified objects on their respective sides, with t the zero morphism. Composition is multiplication in written order. When the two middle objects differ, their product is t and this forces the product of the arrows to be t. The endpoint uniqueness supplies the bijection and the multiplication rule gives its multiplicativity. Transporting the model's unit laws through the equivalence gives the converse.

## References

- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanCancellative.product_unit_iff_eq_cyclicPreservingMultipliers`
- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanConstantSums.CategoryModel`
- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanConstantSums.category_model_spec`
- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanConstantSums.product_unit_iff_category`
- Dependency: [D5/S3/Arith/ResidueRings/MesyanCancellative](MesyanCancellative.md)
