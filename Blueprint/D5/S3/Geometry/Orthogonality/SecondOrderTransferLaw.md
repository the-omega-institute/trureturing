# A second-order law on the three-sphere that sees orientation

## Abstract

On the unit quaternions a point is continued by one step and pushed sideways by a third point. The resulting map of three points commutes with all rotations of four-space. Its coefficients on the three arguments and on their normal are computed. If the strength of the push is not zero and its absolute value is at most one divided by the square of pi, then the map commutes with no isometry of determinant minus one at any three independent points.

A map that assigns a vector to three independent vectors of four-space and commutes with all rotations is a combination of the three arguments and of their normal. It commutes with all isometries exactly when the normal does not occur. `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_tfae` This page gives a natural map in which the normal does occur.

The unit quaternions form the unit sphere of the four-dimensional space $\mathbb{H}$ and a group under multiplication. The product $[x,y,z]=xy^{-1}z$ applies to $z$ the step that leads from $y$ to $x$. The point $[x_{0},x_{-},x_{0}]$ continues the great circle from $x_{-}$ to $x_{0}$ by one more step of the same length. This is motion without a force. Now a third point $y$ acts as a force. It pushes $x_{0}$ sideways, orthogonally to the direction of motion, and the next point is computed from the pushed position. The push is proportional to a real number $s$.

The product of quaternions is not commutative, so there are two ways to combine the push with the step. They are mirror images of each other. This is where the orientation enters.

**Definition 1.1 (Walking along a great circle).**

$$\begin{aligned}&\forall(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(p,v:E),\;\operatorname{Exp}_{p}(v)=\operatorname{cos}\Vert v\Vert \cdot p+\operatorname{sinc}\Vert v\Vert \cdot v\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.sphereExp` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{sinc}(t)=\sin(t)/t$ for $t \neq 0$ and $\operatorname{sinc}(0)=1$. For a unit vector $p$ and a vector $v$ orthogonal to $p$, the result is the end point of the arc of length $\Vert v\Vert$ that starts at $p$ in the direction of $v$.

**Definition 1.2 (The direction from one point to another).**

$$\begin{aligned}&\forall(E:\operatorname{Type}),\;[\operatorname{NormedAddCommGroup}(E)],\;[\operatorname{InnerProductSpace}(\mathbb{R},E)],\\&\forall(p,q:E),\;\operatorname{Log}_{p}(q)=\frac{\operatorname{arccos}\langle p,q\rangle}{\sin(\operatorname{arccos}\langle p,q\rangle)} \cdot (q-\langle p,q\rangle p)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.sphereLog` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For unit vectors $p$ and $q \neq -p$ this is the vector orthogonal to $p$ that points towards $q$ and whose length is the angle between $p$ and $q$. A quotient with denominator zero counts as zero.

**Definition 1.3 (The standard basis).**

$$\begin{aligned}&\operatorname{quaternionBasis}=(1,i,j,k) \in \operatorname{OrthonormalBasis}(\operatorname{Fin}(4),\mathbb{R},\mathbb{H})\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.quaternionBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This basis fixes the orientation of $\mathbb{H}$. The normal of three quaternions with respect to it is written $\operatorname{cross}(x,y,z)$.

**Definition 1.4 (The transfer of a step).**

$$\begin{aligned}&\forall(x,y,z:\mathbb{H}),\;[x,y,z]=xy^{-1}z\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse of zero counts as zero.

**Definition 1.5 (The sideways push).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\\&\quad \operatorname{kick}_{s}(x_{-},x_{0},y)=s \cdot (\Vert u\Vert^{2}c-\langle u,c\rangle u)\;\text{ with} \;u=\operatorname{Log}_{x_{0}}(x_{-}),\;c=\operatorname{Log}_{x_{0}}(y)\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.kick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector $u$ points from $x_{0}$ back to the previous point, and $c$ points to the third point. The push is $s\Vert u\Vert^{2}$ times the part of $c$ that is orthogonal to $u$.

**Definition 1.6 (The law).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\\&\quad \operatorname{law}_{s}(x_{-},x_{0},y)=[[x_{0},x_{-},x_{0}],x_{0},\operatorname{Exp}_{x_{0}}(\operatorname{kick}_{s}(x_{-},x_{0},y))]\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $s=0$ and a unit vector $x_{0}$ the value is $[x_{0},x_{-},x_{0}]$, the continued step.

**Definition 1.7 (The law with the other order of multiplication).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\\&\quad \operatorname{reversedLaw}_{s}(x_{-},x_{0},y)=[\operatorname{Exp}_{x_{0}}(\operatorname{kick}_{s}(x_{-},x_{0},y)),x_{0},[x_{0},x_{-},x_{0}]]\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.reversedLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The same points are combined, but every product $[x,y,z]$ is replaced by $[z,y,x]$.

**Definition 1.8 (The coefficient of the normal).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\\&\quad \operatorname{normalCoefficient}_{s}(x_{-},x_{0},y)=\frac{\sin(\operatorname{arccos}\langle x_{-},x_{0}\rangle) \cdot \sin(\operatorname{sign}(s)\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert)}{\sqrt{\operatorname{det}(\operatorname{Gram}(x_{-},x_{0},y))}}\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.normalCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign of $s$ is $1$, $0$ or $-1$. The denominator is the volume spanned by the three points.

**Theorem 1.9 (Rotations preserve the law and the other isometries reverse it).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H})(Q:\operatorname{O}(\mathbb{H})),\\&\quad (\operatorname{det}(Q)=1 \Rightarrow \operatorname{law}_{s}(Q(x_{-}),Q(x_{0}),Q(y))=Q(\operatorname{law}_{s}(x_{-},x_{0},y)))\\&\quad \land (\operatorname{det}(Q)=-1 \Rightarrow \operatorname{law}_{s}(Q(x_{-}),Q(x_{0}),Q(y))=Q(\operatorname{reversedLaw}_{s}(x_{-},x_{0},y)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{O}(\mathbb{H})$ is the group of linear isometries of $\mathbb{H}$. A rotation of four-space has the form $x \mapsto px\overline{q}$ with unit quaternions $p$ and $q$, and such a map commutes with the product $[x,y,z]$. An isometry of determinant $-1$ has the form $x \mapsto p\overline{x}\overline{q}$. Conjugation reverses the order of the factors, so it exchanges $[x,y,z]$ and $[z,y,x]$. The push is defined by inner products and commutes with both kinds.

**Theorem 1.10 (The four coefficients).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\;\Vert x_{-}\Vert=1 \Rightarrow \Vert x_{0}\Vert=1 \Rightarrow \Vert y\Vert=1 \Rightarrow\\&\operatorname{LinearIndependent}(\mathbb{R},(x_{-},x_{0},y)) \Rightarrow \forall(a,b,e,\delta:\mathbb{R}),\\&\langle x_{-},x_{0}\rangle=a \Rightarrow \langle x_{0},y\rangle=b \Rightarrow \langle x_{-},y\rangle=e \Rightarrow \operatorname{normalCoefficient}_{s}(x_{-},x_{0},y)=\delta \Rightarrow\\&\quad \operatorname{law}_{s}(x_{-},x_{0},y)=\\&\quad \quad (-\operatorname{cos}\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert+\frac{a(ab-e)\delta}{1-a^{2}})x_{-}\\&\quad \quad \quad +(2a\operatorname{cos}\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert+\frac{a(ae-b)\delta}{1-a^{2}})x_{0}\\&\quad \quad \quad +a\delta y+\delta \cdot \operatorname{cross}(x_{-},x_{0},y)\\&\quad \land \operatorname{reversedLaw}_{s}(x_{-},x_{0},y)=\\&\quad \quad (-\operatorname{cos}\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert+\frac{a(ab-e)\delta}{1-a^{2}})x_{-}\\&\quad \quad \quad +(2a\operatorname{cos}\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert+\frac{a(ae-b)\delta}{1-a^{2}})x_{0}\\&\quad \quad \quad +a\delta y-\delta \cdot \operatorname{cross}(x_{-},x_{0},y)\\&\quad \land \Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert=\lvert s\rvert\operatorname{arccos}(a)^{2} \cdot \frac{\operatorname{arccos}(b)}{\sin(\operatorname{arccos}(b))} \cdot \frac{\sqrt{1-a^{2}-b^{2}-e^{2}+2abe}}{\sin(\operatorname{arccos}(a))}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three independent points and their normal form a basis of four-space, so the value of the law has unique coefficients. All of them are functions of the three inner products $a$, $b$ and $e$, as must be the case for a map that commutes with rotations. The number under the root is the Gram determinant of the triple.

The law and its mirror image agree in the coefficients of the arguments. They differ in the sign of the coefficient of the normal.

**Theorem 1.11 (When a mirror cannot be noticed).**

$$\begin{aligned}&\forall(s:\mathbb{R})(x_{-},x_{0},y:\mathbb{H}),\;\Vert x_{-}\Vert=1 \Rightarrow \Vert x_{0}\Vert=1 \Rightarrow \Vert y\Vert=1 \Rightarrow \operatorname{LinearIndependent}(\mathbb{R},(x_{-},x_{0},y)) \Rightarrow\\&\quad ((\forall(Q:\operatorname{O}(\mathbb{H})),\;\operatorname{law}_{s}(Q(x_{-}),Q(x_{0}),Q(y))=Q(\operatorname{law}_{s}(x_{-},x_{0},y)))\\&\quad \quad \Leftrightarrow (\exists(Q:\operatorname{O}(\mathbb{H})),\;\operatorname{det}(Q)=-1 \land \operatorname{law}_{s}(Q(x_{-}),Q(x_{0}),Q(y))=Q(\operatorname{law}_{s}(x_{-},x_{0},y)))\\&\quad \quad \Leftrightarrow \operatorname{law}_{s}(x_{-},x_{0},y) \in \operatorname{span}(\mathbb{R},\{x_{-},x_{0},y\})\\&\quad \quad \Leftrightarrow \operatorname{law}_{s}(x_{-},x_{0},y)=\operatorname{reversedLaw}_{s}(x_{-},x_{0},y)\\&\quad \quad \Leftrightarrow (\exists(k:\mathbb{Z}),\;\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert=k\pi))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_mirror_symmetric_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient of the normal is a nonzero multiple of $\sin\Vert\operatorname{kick}_{s}(x_{-},x_{0},y)\Vert$ when $s \neq 0$. It is zero exactly when the length of the push is a multiple of $\pi$. In that case the push leads to $x_{0}$ or to $-x_{0}$, and the order of multiplication does not matter.

**Theorem 1.12 (A weak push never hides the mirror).**

$$\begin{aligned}&\forall(s:\mathbb{R}),\\&\quad (\exists(x_{-},x_{0},y:\mathbb{H}),\;\Vert x_{-}\Vert=1 \land \Vert x_{0}\Vert=1 \land \Vert y\Vert=1 \land \operatorname{LinearIndependent}(\mathbb{R},(x_{-},x_{0},y))\\&\quad \quad \land \exists(Q:\operatorname{O}(\mathbb{H})),\;\operatorname{det}(Q)=-1 \land \operatorname{law}_{s}(Q(x_{-}),Q(x_{0}),Q(y))=Q(\operatorname{law}_{s}(x_{-},x_{0},y)))\\&\quad \Leftrightarrow (s=0 \lor 1<\lvert s\rvert\pi^{2})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.exists_mirror_symmetric_triple_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three independent unit vectors the angles between $x_{0}$ and the other two points are smaller than $\pi$, so the push is shorter than $\lvert s\rvert\pi^{3}$. It is not zero when $s \neq 0$. If $\lvert s\rvert\pi^{2} \leq 1$, its length therefore lies strictly between $0$ and $\pi$ and is not a multiple of $\pi$. Suppose now that $\lvert s\rvert\pi^{2}>1$. If the arcs from $x_{0}$ to the other two points are orthogonal and both have length $t<\pi$, then the push has length $\lvert s\rvert t^{3}$, and this equals $\pi$ for a suitable $t$.

So for $0<\lvert s\rvert \leq 1/\pi^{2}$ the law commutes with no isometry of determinant $-1$ at any independent triple of unit quaternions. The normal occurs in its value every time. The fourth coefficient of the general form therefore cannot be omitted.

## References

- Truth anchor: `D5/S3/Geometry/Orthogonality/EquivariantTuples.isometry_equivariant_tfae`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.exists_mirror_symmetric_triple_iff`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.kick`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_coefficients`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_isometry`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.law_mirror_symmetric_tfae`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.normalCoefficient`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.quaternionBasis`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.reversedLaw`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.sphereExp`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.sphereLog`
- Truth anchor: `D5/S3/Geometry/Orthogonality/SecondOrderTransferLaw.transfer`
- Dependency: [D5/S3/Geometry/Orthogonality/EquivariantTuples](EquivariantTuples.md)
