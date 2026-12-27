# Rational quaternions and rational rotation matrices

## Abstract

Rational quaternions up to scalar factors form the same group as the rational rotation matrices.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

A nonzero rational quaternion $q$ acts on the pure quaternions $xi+yj+zk$ by $v \mapsto qvq^{-1}$. This is a rotation of space, and it does not change when $q$ is multiplied by a rational number. The class of $q$ up to rational factors is written $[q]$, and $\mathcal{P}=\mathbb{H}(\mathbb{Q})^{\times}/\mathbb{Q}^{\times}$ is the group of these classes.

A rotation matrix is called rational if its nine entries are rational numbers. The rational rotation matrices form the group $\operatorname{SO}_{3}(\mathbb{Q})$. Their columns are orthogonal unit vectors, and their determinant is $1$.

**Definition 1.1 (The rotation matrix of a quaternion).**

$$\begin{aligned}&\forall (q : \mathbb{H}(\mathbb{Q}))(x, y, z, u, v, w : \mathbb{Q}),\\&\quad R_{q}(x, y, z)=(u, v, w) \Leftrightarrow q(xi+yj+zk)q^{-1}=ui+vj+wk\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.rotOf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The columns of $R_{q}$ are the coordinates of $qiq^{-1}$, $qjq^{-1}$ and $qkq^{-1}$. For $q=0$ the inverse is taken to be $0$, and the matrix is $0$.

**Theorem 1.2 (All rational rotations come from rational quaternions).**

$$\begin{aligned}&\exists (\rho : \mathcal{P} \to \operatorname{SO}_{3}(\mathbb{Q})),\;(\forall (x, y \in \mathcal{P}),\;\rho(xy)=\rho(x)\rho(y))\\&\quad \land (\forall (q : \mathbb{H}(\mathbb{Q})),\;q \neq 0 \Rightarrow \rho([q])=R_{q})\\&\quad \land \operatorname{Bijective}(\rho)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.rot_isomorphism` (`✓ std3`). ∎

*Citation.* Michael Baake (1997). *Solution of the coincidence problem in dimensions d ≤ 4*. DOI: [10.1007/978-94-015-8784-6_2](https://doi.org/10.1007/978-94-015-8784-6_2). URL: <https://arxiv.org/abs/math/0605222>.

*Commentary.*

The homomorphism is the map $[q] \mapsto R_{q}$. It is injective because a quaternion that commutes with $i$, $j$ and $k$ is a rational number.

For surjectivity a quaternion is computed from the entries of a rational rotation matrix $M$. Four formulas are available, one of which has first coordinate $1+M_{11}+M_{22}+M_{33}$ and the others $M_{32}-M_{23}$, $M_{13}-M_{31}$ and $M_{21}-M_{12}$. At least one of the four resulting quaternions is not $0$, and each nonzero one has the rotation matrix $M$. No square roots occur.

The correspondence is classical. Baake, Solution of the coincidence problem, equation (3.13), uses it to parametrise $\operatorname{SO}_{3}(\mathbb{Q})$ by integer quaternions.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.rotOf`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism.rot_isomorphism`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
