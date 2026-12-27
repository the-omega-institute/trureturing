# Connected orthogonal groups with plane-closed Lie algebra

## Abstract

Let a connected locally compact group have a faithful continuous representation by orthogonal matrices. Every compact connected Lie group is an example. The span of X, Y and [X, Y] is a subalgebra of its Lie algebra for all X and Y exactly when the group is commutative, or is the group of unit quaternions, or is the group of rotations of three-space.

Rotations of three-space can be composed infinitesimally by the cross product. Two axes and their cross product span everything, and nothing new appears after the first bracket. The theorem below says that this property singles out the rotation group and its double cover, the group of unit quaternions, among all noncommutative connected groups of orthogonal matrices.

Let $G$ be a connected locally compact group with a continuous injective homomorphism into the group $\operatorname{O}(n)$ of orthogonal $n \times n$ matrices. Every compact connected Lie group has one. The group $G$ need not be compact and its image need not be closed. For example, the real line maps into $\operatorname{O}(4)$ by the rotations with the angles $t$ and $\sqrt{2}t$ in two orthogonal planes. The Lie algebra $\operatorname{Lie}(\sigma)$ may be computed in any continuous injective homomorphism $\sigma$ into the invertible elements $A^{ \times }$ of a real Banach algebra $A$. It consists of all $X$ in $A$ for which $t \mapsto \operatorname{exp}(tX)$ comes from a continuous curve in $G$. `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra`

**Theorem 1.1 (Commutative, unit quaternions or rotations).**

$$\begin{aligned}&\forall(G:\operatorname{Type}),\;[\operatorname{TopologicalSpace}(G)],\;[\operatorname{Group}(G)],\;[\operatorname{IsTopologicalGroup}(G)],\;[\operatorname{LocallyCompactSpace}(G)],\;[\operatorname{PreconnectedSpace}(G)],\\&\forall(n:\mathbb{N})(\rho:\operatorname{Hom}(G,\operatorname{O}(n))),\;\operatorname{Continuous}(\rho) \Rightarrow \operatorname{Injective}(\rho) \Rightarrow\\&\forall(A:\operatorname{Type}),\;[\operatorname{NormedRing}(A)],\;[\operatorname{NormedAlgebra}(\mathbb{R},A)],\;[\operatorname{CompleteSpace}(A)],\\&\forall(\sigma:\operatorname{Hom}(G,A^{ \times })),\;\operatorname{Continuous}(\sigma) \Rightarrow \operatorname{Injective}(\sigma) \Rightarrow\\&\quad (\operatorname{PlaneClosed}(\mathbb{R},\operatorname{Lie}(\sigma))\\&\quad \quad \Leftrightarrow (\forall X \in \operatorname{Lie}(\sigma),Y \in \operatorname{Lie}(\sigma),\;[X,Y]=0) \lor \operatorname{Lie}(\sigma) \sim \operatorname{su}(2)\\&\quad \quad \Leftrightarrow (\forall(a,b:G),\;ab=ba) \lor G \sim \mathbb{S}^{3} \lor G \sim \operatorname{SO}(3))\\&\quad \land (\operatorname{Lie}(\sigma) \sim \operatorname{su}(2) \Leftrightarrow G \sim \mathbb{S}^{3} \lor G \sim \operatorname{SO}(3))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.planeClosed_group_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Kirillov, Jr. (2008). *An Introduction to Lie Groups and Lie Algebras*. DOI: [10.1017/CBO9780511755156](https://doi.org/10.1017/CBO9780511755156). URL: <https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf>.

*Commentary.*

Between Lie algebras the sign $\sim$ means an isomorphism of real Lie algebras. Between groups it means an isomorphism that is also a homeomorphism. The property $\operatorname{PlaneClosed}$ says that the span of $X$, $Y$ and $[X,Y]$ is always a subalgebra. `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed` The group of unit quaternions is written $\mathbb{S}^{3}$. It is isomorphic to the group $\operatorname{SU}(2)$ of unitary $2 \times 2$ matrices of determinant one.

The first equivalence is a statement about Lie algebras. In the representation $\rho$ the Lie algebra consists of skew-symmetric matrices, and $\langle X,Y\rangle=\operatorname{tr}(X^{T}Y)$ is an invariant inner product. So `D5/S3/Algebra/PlaneClosedLie/CompactForm.planeClosed_iff_of_posDef` applies. By `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_equiv` the result does not depend on the representation.

For the second equivalence, an abelian Lie algebra makes a neighbourhood of the identity commutative, and this neighbourhood generates the connected group. If the Lie algebra is $\operatorname{su}(2)$, then the group is the image of $\mathbb{S}^{3}$ under a homomorphism with kernel in $\{1,-1\}$. `D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover.exists_cover_of_generatorSubalgebra_su2` Such an image is $\mathbb{S}^{3}$ or $\operatorname{SO}(3)$. `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.equiv_of_kernel_in_sign`

The three possibilities for $G$ exclude each other. The groups $\mathbb{S}^{3}$ and $\operatorname{SO}(3)$ are not commutative. They are not isomorphic, because the only elements of $\mathbb{S}^{3}$ with square one are $1$ and $-1$, while $\operatorname{SO}(3)$ contains a half turn about every axis.

The orthogonal representation is needed. The group of real $2 \times 2$ matrices of determinant one is connected and locally compact and has the plane-closed Lie algebra $\operatorname{sl}(2,\mathbb{R})$, but no continuous injective homomorphism into a group $\operatorname{O}(n)$. Connectedness is needed as well: $\operatorname{O}(2)$ is not commutative, although its Lie algebra has dimension one. The group need not be compact; an example is the real line.

## References

- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/CompactForm.planeClosed_iff_of_posDef`
- Truth anchor: `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.equiv_of_kernel_in_sign`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.planeClosed_group_tfae`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_equiv`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover.exists_cover_of_generatorSubalgebra_su2`
- Dependency: [D5/S3/Algebra/PlaneClosedLie/Classification](../../../Algebra/PlaneClosedLie/Classification.md)
- Dependency: [D5/S3/Algebra/PlaneClosedLie/CompactForm](../../../Algebra/PlaneClosedLie/CompactForm.md)
- Dependency: [D5/S3/Geometry/Rotations/UnitQuaternionQuotients](../../../Geometry/Rotations/UnitQuaternionQuotients.md)
- Dependency: [D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence](RepresentationIndependence.md)
- Dependency: [D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover](UnitQuaternionCover.md)
