# Which quaternions are products of axis quaternions

## Abstract

A rotation given by a primitive integer quaternion is a product of rational rotations about the coordinate axes exactly when no prime of the form 4n + 3 divides the norm.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

A nonzero rational quaternion $q$ acts on the pure quaternions $xi+yj+zk$ by $v \mapsto qvq^{-1}$. This is a rotation of space, and it does not change when $q$ is multiplied by a rational number. The class of $q$ up to rational factors is written $[q]$, and $\mathcal{P}=\mathbb{H}(\mathbb{Q})^{\times}/\mathbb{Q}^{\times}$ is the group of these classes.

The rotations about the axis $e \in \{i, j, k\}$ are the classes $[a+be]$ with rational $a$ and $b$. They form a group $T_{e}$. The three groups together generate the subgroup $\mathcal{A}$ of $\mathcal{P}$.

An integer quaternion is called primitive if no integer larger than $1$ divides all four coordinates.

A product of the quaternions $a_{1}+b_{1}e_{1}$, $a_{2}+b_{2}e_{2}$ and so on has a norm that is a product of sums of two squares. After removal of common factors no prime that leaves remainder $3$ on division by $4$ divides it. The theorem says that this is the only obstruction.

**Theorem 1.1 (The norm criterion).**

$$\begin{aligned}&\forall (q : \mathbb{H}(\mathbb{Z})),\;\operatorname{Primitive}(q) \Rightarrow\\&\quad ([q] \in \mathcal{A} \Leftrightarrow (\forall (p : \mathbb{N}),\;\operatorname{prime}(p) \land p \operatorname{mod} 4=3 \Rightarrow \neg (p \mid \operatorname{N}(q))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For example $[1+2i+2j+2k]$ is a product of axis rotations, because the norm is $13$. In fact $(1-2i)(3+2j)(1-2k)=-5(1+2i+2j+2k)$. The class $[1+i+j]$ is not such a product, because the norm is $3$.

The condition concerns a primitive representative. The quaternion $3+3i$ has norm $18$, but its class is $[1+i]$.

The proof that the condition suffices is by induction on the norm. The prime $2$ is removed by the quaternions $1+e$. Let $p$ be a prime factor of $\operatorname{N}(q)$ that leaves remainder $1$. Modulo $p$ the quaternions become the matrices with two rows and two columns, and $q$ becomes a singular matrix, whose image is a line. If $g$ is a quaternion $A+Bi$ that moves this line to an eigenvector of $j$, then a left factor $a+bj$ of norm $p$ splits off from $gq$.

The rotation must not introduce primes that are at least $p$. This is the point where the quotients of small Gaussian integers from `D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.exists_small_gaussian_quotient` are used. They supply quaternions $A+Bi$ that move the line to any wanted place, apart from two fixed ones, and whose norms have only prime factors below $p$. The induction then runs over the primes.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.exists_small_gaussian_quotient`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisSubgroup](AxisSubgroup.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers](SmallGaussianIntegers.md)
