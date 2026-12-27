# Comparison structures with plane-closed Lie algebra

## Abstract

Points that can be compared in pairs, together with a rule for moving a comparison from one place to another, form a group as soon as a base point is chosen. If the comparison is complete, connected and of finite rank and the Lie algebra of this group is plane-closed, then the group is commutative, or consists of the unit quaternions, or consists of the rotations of three-space.

Consider the possible orientations of a rigid body in space. No orientation is preferred, but two of them can be compared, and the rotation that leads from one to another can be applied to a third one. This is the situation described by a comparison structure. It consists of a set $M$, of a map that assigns to three points $x$, $y$, $z$ a fourth point $[x,y,z]$, and of a number $\kappa(x,y)$ for every pair. The point $[x,y,z]$ is the result of applying to $z$ the step from $y$ to $x$. The laws are $[x,x,z]=z$, $[x,z,z]=x$ and $[[x,y,z],u,v]=[x,y,[z,u,v]]$. The number $\kappa(x,y)$ is called the reading. It is symmetric, not negative and equal to one exactly for equal points. It satisfies $\kappa([u,v,x],[u,v,y])=\kappa(x,y)$ and $\kappa([x,u,v],[y,u,v])=\kappa(x,y)$. For finitely many points the matrix of their mutual readings is positive semidefinite. `D5/S3/Quantum/AURICOmega/TernaryComparisonGroup.TernaryComparison`

A base point $o$ turns $M$ into a group with the product $xy=[x,o,y]$ and the identity $o$. This group is written $M_{o}$. It carries the topology in which points are close when their reading is close to one. Three conditions make the structure finite-dimensional and connected. The structure is reading-complete if every sequence with mutual readings tending to one has a limit. `D5/S3/Quantum/AURICOmega/TernaryComparisonIsomorphism.ReadingComplete` It is chain-connected if any two points are joined by finite chains with readings as close to one as desired. It has a feature rank $r$ if the reading is the inner product of vectors assigned to the points in $r$-dimensional space.

The structure is noncommutative if $[x,y,z] \neq [z,y,x]$ for some points. The Lie algebra of $M_{o}$ is computed in a continuous injective homomorphism $\sigma$ into the invertible elements $A^{ \times }$ of a real Banach algebra and is written $\operatorname{Lie}(\sigma)$. `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra` The sign $\sim$ between groups means an isomorphism that is also a homeomorphism, and $\mathbb{S}^{3}$ is the group of unit quaternions.

**Theorem 1.1 (The group is a compact connected matrix group).**

$$\begin{aligned}&\forall(M:\operatorname{Type})(C:\operatorname{TernaryComparison}(M)),\;\operatorname{ReadingComplete}(C) \Rightarrow \operatorname{ChainConnected}(C) \Rightarrow \forall(r:\mathbb{N}),\;\operatorname{HasFeatureRank}(C,r) \Rightarrow \forall(o:M),\\&\quad \operatorname{IsTopologicalGroup}(M_{o}) \land \operatorname{CompactSpace}(M_{o}) \land \operatorname{ConnectedSpace}(M_{o})\\&\quad \land \exists(n:\mathbb{N}),\;n \leq r \land \exists(\rho:\operatorname{Hom}(M_{o},\operatorname{O}(n))),\;\operatorname{IsClosedEmbedding}(\rho)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.compact_connected_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{O}(n)$ is the group of orthogonal $n \times n$ matrices. The group $M_{o}$ is therefore isomorphic to a closed subgroup of $\operatorname{O}(n)$, which is a compact Lie group. The size $n$ can be chosen at most equal to $r$.

The feature vectors of the points lie on a sphere, because $\kappa(x,x)=1$. The group acts on them by isometries of their span, and this gives $\rho$. So $n$ is the dimension of this span. Completeness of the reading makes the set of feature vectors closed in the sphere, so it is compact. Chains with readings close to one prevent it from splitting into two closed parts.

Completeness is needed. Take the real numbers with $[x,y,z]=x-y+z$ and $\kappa(x,y)=(2+\operatorname{cos}(x-y)+\operatorname{cos}(\sqrt{2}(x-y)))/4$. All other hypotheses hold. The points form a dense line in a torus, and the group is not compact.

**Theorem 1.2 (Three possibilities).**

$$\begin{aligned}&\forall(M:\operatorname{Type})(C:\operatorname{TernaryComparison}(M)),\;\operatorname{ReadingComplete}(C) \Rightarrow \operatorname{ChainConnected}(C) \Rightarrow \forall(r:\mathbb{N}),\;\operatorname{HasFeatureRank}(C,r) \Rightarrow \forall(o:M),\\&\forall(A:\operatorname{Type}),\;[\operatorname{NormedRing}(A)],\;[\operatorname{NormedAlgebra}(\mathbb{R},A)],\;[\operatorname{CompleteSpace}(A)],\\&\forall(\sigma:\operatorname{Hom}(M_{o},A^{ \times })),\;\operatorname{Continuous}(\sigma) \Rightarrow \operatorname{Injective}(\sigma) \Rightarrow\\&\quad (\operatorname{PlaneClosed}(\mathbb{R},\operatorname{Lie}(\sigma)) \Leftrightarrow (\forall(x,y,z:M),\;[x,y,z]=[z,y,x]) \lor M_{o} \sim \mathbb{S}^{3} \lor M_{o} \sim \operatorname{SO}(3))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.comparison_planeClosed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first alternative says that the structure is commutative. The property $\operatorname{PlaneClosed}$ says that the span of $X$, $Y$ and $[X,Y]$ is a subalgebra for all $X$ and $Y$. `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed` A homomorphism $\sigma$ as in the statement always exists, by the preceding theorem. The result follows from the corresponding statement about connected groups of orthogonal matrices. `D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.planeClosed_group_tfae`

The condition on chains is needed. For example, take the six permutations of three objects with $[x,y,z]=xy^{-1}z$ and with $\kappa(x,y)=0$ for different permutations. This structure is reading-complete and has feature rank six. Its Lie algebra is zero and therefore plane-closed, but the group is not commutative and is finite. The structure is not chain-connected.

**Theorem 1.3 (A unique opposite point excludes the rotation group).**

$$\begin{aligned}&\forall(M:\operatorname{Type})(C:\operatorname{TernaryComparison}(M))(o,z:M),\;z \neq o \Rightarrow (\forall(y:M),\;\kappa_{C}(o,y)=\kappa_{C}(o,z) \Rightarrow y=z) \Rightarrow\\&\quad zz=o \land (\forall(g:M),\;gz=zg) \land \neg\exists(e:\operatorname{MulEquiv}(M_{o},\operatorname{SO}(3)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.central_involution_of_unique_reading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The products are those of the group $M_{o}$. The set $\operatorname{MulEquiv}(M_{o},\operatorname{SO}(3))$ consists of all isomorphisms of groups, and nothing is required about the topology. The hypothesis says that $z$ is the only point with its reading to the base point. Completeness, connectedness and finite rank are not assumed.

The reading does not change when both points are multiplied by the same element, on the left or on the right. So $gzg^{-1}$ has the same reading to $gog^{-1}=o$ as $z$, and $\kappa(o,z^{-1})=\kappa(z,o)$. By the hypothesis $gzg^{-1}=z$ and $z^{-1}=z$. In the rotation group only the identity commutes with everything, so there is no such $z$.

The theorem applies when every point has exactly one opposite point, that is, one point with reading zero. Then the rotation group cannot occur in the preceding theorem. The unit quaternions with the reading $(1+\langle x,y\rangle)/2$ are an example, with $o=1$ and $z=-1$.

**Theorem 1.4 (Both noncommutative groups occur).**

$$\begin{aligned}&(\exists(N:\operatorname{Type})(C:\operatorname{TernaryComparison}(N)),\;\operatorname{ReadingComplete}(C) \land \operatorname{ChainConnected}(C)\\&\quad \quad \land (\exists(r:\mathbb{N}),\;\operatorname{HasFeatureRank}(C,r)) \land \operatorname{Noncommutative}(C)\\&\quad \quad \land (\forall(x:N),\;\exists!(y:N),\;\kappa_{C}(x,y)=0)\\&\quad \quad \land \forall(o:N),\;\exists(e:N_{o} \sim \mathbb{S}^{3}),\;\forall(x,y:N),\;\kappa_{C}(x,y)=\frac{1+\langle e(x),e(y)\rangle}{2})\\&\land (\exists(N:\operatorname{Type})(C:\operatorname{TernaryComparison}(N)),\;\operatorname{ReadingComplete}(C) \land \operatorname{ChainConnected}(C)\\&\quad \quad \land (\exists(r:\mathbb{N}),\;\operatorname{HasFeatureRank}(C,r)) \land \operatorname{Noncommutative}(C)\\&\quad \quad \land (\forall(x:N),\;\exists(y,z:N),\;y \neq z \land \kappa_{C}(x,y)=0 \land \kappa_{C}(x,z)=0)\\&\quad \quad \land \forall(o:N),\;\exists(e:N_{o} \sim \operatorname{SO}(3)),\;\forall(x,y:N),\;\kappa_{C}(x,y)=\frac{1+\operatorname{tr}(e(x)e(y)^{-1})}{4})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.su2_and_so3_occur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first structure consists of the unit quaternions with $[x,y,z]=xy^{-1}z$ and with the reading $(1+\langle x,y\rangle)/2$. The point opposite to $x$ is $-x$. The second structure consists of the unit quaternions modulo sign with the reading $\langle x,y\rangle^{2}$. In terms of rotations this is the formula in the statement. `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.exists_rotation_equiv` Two rotations have reading zero when they differ by a half turn, and there is a half turn about every axis.

So neither of the two noncommutative possibilities can be removed, and the number of opposite points distinguishes the two structures.

## References

- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed`
- Truth anchor: `D5/S3/Geometry/Rotations/UnitQuaternionQuotients.exists_rotation_equiv`
- Truth anchor: `D5/S3/Quantum/AURICOmega/TernaryComparisonGroup.TernaryComparison`
- Truth anchor: `D5/S3/Quantum/AURICOmega/TernaryComparisonIsomorphism.ReadingComplete`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.central_involution_of_unique_reading`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.compact_connected_group`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.comparison_planeClosed_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.su2_and_so3_occur`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.planeClosed_group_tfae`
- Dependency: [D5/S3/Quantum/AURICOmega/InvariantGramRepresentation](../../AURICOmega/InvariantGramRepresentation.md)
- Dependency: [D5/S3/Quantum/AURICOmega/TernaryComparisonGroup](../../AURICOmega/TernaryComparisonGroup.md)
- Dependency: [D5/S3/Quantum/AURICOmega/TernaryComparisonIsomorphism](../../AURICOmega/TernaryComparisonIsomorphism.md)
- Dependency: [D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups](../../Analysis/LinearGroups/PlaneClosedGroups.md)
