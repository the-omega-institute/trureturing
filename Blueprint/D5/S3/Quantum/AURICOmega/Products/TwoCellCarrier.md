# The configurations of two quaternion cells up to a common sign

## Abstract

The linear isometries of the quaternions are the maps v -> p v q^(-1), of determinant one, and v -> p conj(v) q^(-1), of determinant -1, with unit quaternions p and q; pairs of unit quaternions, identified when their joint reading at weight one is one, form the group SO(4).

**Theorem 1.1 (Rotations of the quaternions).**

$$\forall A \in \operatorname{O}(\mathbb{H}),\ \operatorname{det}(A) = 1 \iff \exists p, q \in \operatorname{unitary}(\mathbb{H}),\ \forall v \in \mathbb{H},\ A(v) = p v q^{-1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.det_eq_one_iff_exists_mul_mul_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here O(H) is the set of real-linear bijections of the quaternions H that preserve the norm, and det is the determinant of a real-linear map of the four-dimensional real space H. Such a map A has determinant one exactly when there are unit quaternions p and q with A(v) = p v q^(-1) for every quaternion v.

For a unit quaternion u the reflection in the orthogonal complement of u is w -> -u conj(w) u, and it has determinant -1. Composing it with w -> p w q gives a map w -> p' conj(w) q', and composing it with w -> p conj(w) q gives a map w -> p' w q', again with unit quaternions p' and q'. By induction, a product of an even number of reflections has determinant one and is of the form w -> p w q, and a product of an odd number has determinant -1 and is of the form w -> p conj(w) q. By the theorem of Cartan and Dieudonne every element of O(H) is a product of reflections. If its determinant is one, it is of the first form, and the inverse of the right-hand factor is the q of the statement.

Conversely, every unit quaternion is the square of a unit quaternion. With p = r^2 and q = s^2 the map v -> p v q^(-1) is the map v -> r v s^(-1) applied twice. The determinant of the latter is 1 or -1, so the determinant of its square is one.

The second form belongs to determinant -1, as the next theorem states. The determinant of an element of O(H) is 1 or -1, so the two theorems together describe all of O(H).

**Theorem 1.2 (Isometries of the quaternions of determinant minus one).**

$$\forall A \in \operatorname{O}(\mathbb{H}),\ \operatorname{det}(A) = -1 \iff \exists p, q \in \operatorname{unitary}(\mathbb{H}),\ \forall v \in \mathbb{H},\ A(v) = p \overline{v} q^{-1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.det_eq_neg_one_iff_exists_mul_star_mul_inv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bar is quaternion conjugation. An element A of O(H) has determinant -1 exactly when there are unit quaternions p and q with A(v) = p conj(v) q^(-1) for every quaternion v. For p = q = 1 this is conjugation itself.

By the case analysis in the proof of the previous theorem, every element of O(H) either has determinant one and is of the form w -> p w q, or has determinant -1 and is of the form w -> p conj(w) q. This gives p and q when the determinant is -1. Conversely, let A(v) = p conj(v) q^(-1). The reflection in the orthogonal complement of 1 is w -> -conj(w) and has determinant -1. Applying first this reflection and then A gives v -> (-p) v q^(-1), which has determinant one by the previous theorem. Hence A has determinant -1.

**Definition 1.3 (Identification of configurations of reading one).**

$$x \sim y \iff \kappa_{1}(x,y) = 1,\quad x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H})$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.readingOneCon` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A configuration is a pair x = (x_1, x_2) of unit quaternions, and configurations are multiplied cell by cell. The joint reading at weight one is kappa_1(x, y) = (1 + inner(x_1, y_1) inner(x_2, y_2))/2. Two configurations are identified when their reading is one, which happens exactly when y = x or y = (-x_1, -x_2). This is an equivalence relation, and it is compatible with the product: if x ~ y and x' ~ y', then x x' ~ y y'. Hence the classes form a group.

**Theorem 1.4 (The classes form the group SO(4)).**

$$\exists e \in \operatorname{Iso}((\operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}))/\sim,\operatorname{SO}(4)),\ (\forall x \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \forall v \in \mathbb{H},\ e([x]) \operatorname{coord}(v) = \operatorname{coord}(x_{1} v x_{2}^{-1})) \land\ (\forall x, y \in \operatorname{unitary}(\mathbb{H}) \times \operatorname{unitary}(\mathbb{H}),\ \kappa_{1}(x,y) = \frac{1}{2}(1 + \frac{1}{4}\operatorname{tr}(e([x])^{T} e([y]))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.exists_mulEquiv_specialOrthogonalGroup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iso stands for the group isomorphisms, SO(4) is the group of real orthogonal matrices of size four with determinant one, [x] is the class of x, and coord(v) is the column of the four components of v in the basis 1, i, j, k. There is a group isomorphism e from the group of classes onto SO(4) such that e([x]) is the matrix of the map v -> x_1 v x_2^(-1). The second cell acts by its inverse, so that the action respects the product of configurations. The first condition determines e.

In this picture the reading is a trace: for the matrices X and Y of the classes of x and y it is (1 + tr(X^T Y)/4)/2.

Sending x to the matrix of v -> x_1 v x_2^(-1) is a homomorphism into SO(4), and by the first theorem it is onto. The trace of v -> p v q^(-1) is four times the product of the real parts of p and q. The matrix X^T Y belongs to x^(-1) y, and the real part of x_a^(-1) y_a is inner(x_a, y_a); this gives the formula for the reading. If two configurations have the same matrix, the formula shows that their reading equals the reading of a configuration with itself, which is one. If their reading is one, they differ by a common sign, which cancels in x_1 v x_2^(-1). So the homomorphism identifies exactly the configurations of reading one, and the isomorphism follows.

Changing the sign of one cell only is not such an identification. The configuration (1, -1) acts by v -> -v, which has determinant one in dimension four, and its reading against (1, 1) is zero. The module does not state this example as a theorem. The determinant is the case p = 1, q = -1 of the first theorem, and the zero is the value of the joint reading after a flip of the second cell.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.det_eq_neg_one_iff_exists_mul_star_mul_inv`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.det_eq_one_iff_exists_mul_mul_inv`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.exists_mulEquiv_specialOrthogonalGroup`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/TwoCellCarrier.readingOneCon`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/TwoCellReading](TwoCellReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/UnitQuaternionPolar](../UnitQuaternionPolar.md)
