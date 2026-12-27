# Denominators of rational rotations

## Abstract

The least common denominator of the rotation matrix of a primitive integer quaternion is the odd part of its norm.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

An integer quaternion is called primitive if no integer larger than $1$ divides all four coordinates.

The rotation matrix $R_{q}$ of a nonzero quaternion describes $v \mapsto qvq^{-1}$ on the pure quaternions. For an integer quaternion the entries of $\operatorname{N}(q)R_{q}$ are integers, so $\operatorname{N}(q)$ is a common denominator. It is not always the least one. For $q=1+i$ the norm is $2$ and the matrix is a quarter turn with integer entries.

**Definition 1.1 (The least common denominator of a matrix).**

$$\begin{aligned}&\forall (M : \mathbb{Q}^{3 \times 3})(n : \mathbb{N}),\;\operatorname{lcd}(M) \mid n \Leftrightarrow\\&\quad (\forall (r, s \in \{1, 2, 3\}),\;nM_{rs} \in \mathbb{Z})\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number $\operatorname{lcd}(M)$ is the least common multiple of the nine denominators in lowest terms.

**Theorem 1.2 (The odd part of the norm).**

$$\begin{aligned}&\forall (q : \mathbb{H}(\mathbb{Z})),\;\operatorname{Primitive}(q) \Rightarrow\\&\quad \operatorname{lcd}(R_{q}) \operatorname{mod} 2=1 \land (\exists (m \in \{0, 1, 2\}),\;\operatorname{N}(q)=2^{m} \cdot \operatorname{lcd}(R_{q}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf` (`✓ std3`). ∎

*Citation.* Michael Baake (1997). *Solution of the coincidence problem in dimensions d ≤ 4*. DOI: [10.1007/978-94-015-8784-6_2](https://doi.org/10.1007/978-94-015-8784-6_2). URL: <https://arxiv.org/abs/math/0605222>.

*Commentary.*

The denominator of a rational rotation is always odd, and it is obtained from the norm of the primitive quaternion by removing the factor $1$, $2$ or $4$. All three factors occur. The quaternions $1$, $1+i$ and $1+i+j+k$ have the norms $1$, $2$ and $4$, and their rotation matrices have integer entries.

The trace of $R_{q}$ and its diagonal entries give $4a^{2}$, $4b^{2}$, $4c^{2}$ and $4d^{2}$ after multiplication by $\operatorname{N}(q)$, where $a$, $b$, $c$ and $d$ are the coordinates of $q$. A common denominator smaller than the odd part of the norm would therefore leave an odd prime that divides all coordinates. The powers of two are controlled by `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row`.

This is Proposition 3.2 of Baake, Solution of the coincidence problem, together with the remark after it.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality.two_pow_dvd_normSq_iff_row`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators.lcd_rotOf`
- Dependency: [D5/S3/Geometry/Rotations/QuaternionRotationTwoIntegrality](../QuaternionRotationTwoIntegrality.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism](RotationIsomorphism.md)
