# The rotation group as a quotient of the unit quaternions

## Abstract

Every rotation of three-space comes from exactly two unit quaternions, which differ by their sign. The unit quaternions modulo sign are therefore the rotation group, also as a topological space, and the unit quaternions have no other quotients by a group of signs.

A quaternion $w=a+bi+cj+dk$ has a real part $a$ and an imaginary part $\operatorname{Im}(w)=(b,c,d)$, which is a vector of three-space. The quaternions of length one form a group $\mathbb{S}^{3}$, the unit sphere of four-space. For $p$ in this group the map $w \mapsto pw\overline{p}$ fixes the real part and turns the imaginary part. In this way unit quaternions describe rotations. The quaternions $p$ and $-p$ describe the same rotation.

The group $\mathbb{S}^{3}/\{1,-1\}$ consists of the classes $[p]=\{p,-p\}$. On it there is the function $\kappa([p],[q])=\langle p,q\rangle^{2}$, which does not depend on the choice of the signs. `D5/S3/Quantum/AURICOmega/ProjectiveQuaternionModel.projectiveModel` The sign $\sim$ below stands for an isomorphism of groups that is also a homeomorphism.

**Theorem 1.1 (Unit quaternions modulo sign are the rotation group).**

$$\begin{aligned}&\exists(e:\mathbb{S}^{3}/\{1,-1\} \sim \operatorname{SO}(3)),\\&\quad (\forall(p:\mathbb{S}^{3})(w:\mathbb{H}),\;e([p]) \cdot \operatorname{Im}(w)=\operatorname{Im}(pw\overline{p}))\\&\quad \land \forall(x,y:\mathbb{S}^{3}/\{1,-1\}),\;\kappa(x,y)=\frac{1+\operatorname{tr}(e(x)e(y)^{-1})}{4}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.exists_rotation_equiv` (`✓ std3`). ∎

*Citation.* Alexander Kirillov, Jr. (2008). *An Introduction to Lie Groups and Lie Algebras*. DOI: [10.1017/CBO9780511755156](https://doi.org/10.1017/CBO9780511755156). URL: <https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf>.

*Commentary.*

The group $\operatorname{SO}(3)$ consists of the real $3 \times 3$ matrices $R$ with $R^{T}R=1$ and determinant one. The first clause determines the isomorphism $e$. The rotation $e([p])$ is the one given by $w \mapsto pw\overline{p}$.

Every rotation by an angle $\theta$ about an axis $v$ of length one comes from the quaternion with real part $\operatorname{cos}(\theta/2)$ and imaginary part $\sin(\theta/2)v$. This shows that all rotations are reached. A quaternion that gives the identity commutes with $i$, $j$ and $k$, so it is real and equals $1$ or $-1$. The map is a homeomorphism because the unit sphere is compact.

The second clause expresses the function $\kappa$ by the angle between two rotations. The trace of a rotation by $\theta$ is $1+2\operatorname{cos}(\theta)$, and $(1+1+2\operatorname{cos}(\theta))/4=\operatorname{cos}(\theta/2)^{2}$. So $\kappa(x,y)$ is one for equal rotations and zero when the two rotations differ by a half turn.

**Theorem 1.2 (Quotients by signs).**

$$\begin{aligned}&\forall(K:\operatorname{Type}),\;[\operatorname{Group}(K)],\;[\operatorname{TopologicalSpace}(K)],\;[\operatorname{Hausdorff}(K)],\\&\forall(F:\operatorname{Hom}(\mathbb{S}^{3},K)),\;\operatorname{Continuous}(F) \Rightarrow \operatorname{Surjective}(F) \Rightarrow\\&(\forall(p:\mathbb{S}^{3}),\;F(p)=1 \Rightarrow p=1 \lor p=-1) \Rightarrow\\&\quad (\exists(e:K \sim \mathbb{S}^{3}),\;\forall(p:\mathbb{S}^{3}),\;e(F(p))=p)\\&\quad \lor \exists(e:K \sim \operatorname{SO}(3)),\;\forall(p:\mathbb{S}^{3})(w:\mathbb{H}),\;e(F(p)) \cdot \operatorname{Im}(w)=\operatorname{Im}(pw\overline{p})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.equiv_of_kernel_in_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Kirillov, Jr. (2008). *An Introduction to Lie Groups and Lie Algebras*. DOI: [10.1017/CBO9780511755156](https://doi.org/10.1017/CBO9780511755156). URL: <https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf>.

*Commentary.*

Here $\operatorname{Hom}(\mathbb{S}^{3},K)$ is the set of group homomorphisms. The kernel of $F$ is a subgroup of $\{1,-1\}$, so there are two cases. If it is trivial, then $F$ is a continuous bijection from a compact space onto a Hausdorff space and hence a homeomorphism. If it is $\{1,-1\}$, then $F$ gives a homeomorphism from the quotient onto $K$, and the quotient is the rotation group.

The statement also says which isomorphism occurs. In the first case it is the inverse of $F$. In the second case it sends $F(p)$ to the rotation $w \mapsto pw\overline{p}$.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.equiv_of_kernel_in_sign`
- Truth anchor: `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.exists_rotation_equiv`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveQuaternionModel.projectiveModel`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveQuaternionModel](../../Quantum/AURICOmega/ProjectiveQuaternionModel.md)
