# Products of rational rotations about the coordinate axes

## Abstract

A rational rotation is a product of rational rotations about the coordinate axes exactly when every prime factor of its denominator has the form 4n + 1.

Every rotation of space is a product of three rotations about coordinate axes. The factors have irrational entries in general, even if the product has rational entries. This page determines which rational rotations are products of rational rotations about the axes when any number of factors is allowed.

The least common denominator $\operatorname{lcd}(R)$ of a rational rotation $R$ is the least positive integer $n$ for which all entries of $nR$ are integers. The rational rotations form the group $\operatorname{SO}_{3}(\mathbb{Q})$.

**Definition 1.1 (Rational rotations about a coordinate axis).**

$$\begin{aligned}&\forall (b \in \{1, 2, 3\}),\;A_{b}=\{R \in \operatorname{SO}_{3}(\mathbb{Q}) \mid Re_{b}=e_{b}\}\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.axisRot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A rotation about the third axis has the entries $c$ and $s$ with $c^{2}+s^{2}=1$. An example with denominator $5$ is $c=3/5$ and $s=4/5$.

**Theorem 1.2 (The denominator criterion).**

$$\begin{aligned}&\forall (R \in \operatorname{SO}_{3}(\mathbb{Q})),\\&\quad (R \in \langle A_{1} \cup A_{2} \cup A_{3} \rangle \Leftrightarrow (\forall (p : \mathbb{N}),\;\operatorname{prime}(p) \land p \mid \operatorname{lcd}(R) \Rightarrow p \operatorname{mod} 4=1))\\&\quad \land (\forall (a, b \in \{1, 2, 3\}),\;a \neq b \Rightarrow\\&\quad \quad (R \in \langle A_{a} \cup A_{b} \rangle \Leftrightarrow (\forall (p : \mathbb{N}),\;\operatorname{prime}(p) \land p \mid \operatorname{lcd}(R) \Rightarrow p \operatorname{mod} 4=1)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.mem_closure_axisRot_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group $\langle S \rangle$ is the set of finite products of elements of $S$ and their inverses. The criterion is the same for all three axes and for any two of them, so a product of rotations about three axes can be rewritten with two axes.

The denominator of a rational rotation is always odd. If it is $1$, $5$, $13$, $25$ or $65$, the rotation is a product of axis rotations. If it is $3$, $7$ or $15$, it is not. The rotation by $120$ degrees about the diagonal has denominator $1$ and is a product of two quarter turns.

The rotation with matrix $R_{q}$ for a primitive integer quaternion $q$ has the odd part of $\operatorname{N}(q)$ as its denominator, by `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf`. The criterion is then the translation of `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff` along the isomorphism between quaternion classes and rational rotations.

**Theorem 1.3 (No larger primes are needed).**

$$\begin{aligned}&\forall (X : \mathbb{N})(a, b \in \{1, 2, 3\}),\;a \neq b \Rightarrow\\&\quad \langle \{R \in A_{a} \cup A_{b} \mid \forall (p : \mathbb{N}),\;\operatorname{prime}(p) \land p \mid \operatorname{lcd}(R) \Rightarrow p \operatorname{mod} 4=1 \land p \leq X\} \rangle\\&\quad =\{R \in \operatorname{SO}_{3}(\mathbb{Q}) \mid \forall (p : \mathbb{N}),\;\operatorname{prime}(p) \land p \mid \operatorname{lcd}(R) \Rightarrow p \operatorname{mod} 4=1 \land p \leq X\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.closure_axisRot_bounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors can be chosen with denominators whose prime factors do not exceed the largest prime factor of the denominator of $R$. The bound concerns the primes and not the denominators themselves or the number of factors.

Any two of the three axes suffice. A quarter turn about one of them moves the other to the third axis, and quarter turns have denominator $1$.

For $X<5$ the theorem describes the $24$ rotations with integer entries. They are the rotations of a cube, and the quarter turns about two axes generate them.

Smaller primes are needed in general. A rotation of denominator $13$ may require factors of denominator $5$, as shown in `D5/S3/Geometry/Rotations/RationalAxisProducts/MissedRotations.denominator_thirteen_detour`.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.axisRot`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.closure_axisRot_bounded`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisRotations.mem_closure_axisRot_iff`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/MissedRotations.denominator_thirteen_detour`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration](AxisGeneration.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisSubgroup](AxisSubgroup.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators](Denominators.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism](RotationIsomorphism.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers](SmallGaussianIntegers.md)
