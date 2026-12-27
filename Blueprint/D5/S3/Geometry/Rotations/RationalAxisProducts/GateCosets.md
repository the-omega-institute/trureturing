# Quaternion gates and the cosets of the axis group

## Abstract

The finest description of rational rotations that ignores turns about one axis and is respected by sixty-four quaternion gates is given by the cosets of the axis group.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

A nonzero rational quaternion $q$ acts on the pure quaternions $xi+yj+zk$ by $v \mapsto qvq^{-1}$. This is a rotation of space, and it does not change when $q$ is multiplied by a rational number. The class of $q$ up to rational factors is written $[q]$, and $\mathcal{P}=\mathbb{H}(\mathbb{Q})^{\times}/\mathbb{Q}^{\times}$ is the group of these classes.

The rotations about the axis $e \in \{i, j, k\}$ are the classes $[a+be]$ with rational $a$ and $b$. They form a group $T_{e}$. The three groups together generate the subgroup $\mathcal{A}$ of $\mathcal{P}$.

For signs $a_{1}, a_{2}, a_{3} \in \{1, -1\}$ let $u_{a}=(1+a_{1}i+a_{2}j+a_{3}k)/2$. This quaternion has norm $1$, and its rotation is a rotation by $120$ degrees about a diagonal of the cube. A pair $g=(a, b)$ of sign triples defines the gate $g(q)=u_{a}q\overline{u_{b}}$. There are $64$ gates.

Suppose that a rotation $[q]$ is to be recorded only up to a turn about the first axis that is performed before it. Then $[q]$ and $[q]x$ are regarded as the same for every $x \in T_{i}$. The gates do not respect this identification, since the factor on the right moves the axis. The question is what remains visible if the identification is enlarged until every gate respects it.

**Theorem 1.1 (A gate acts on cosets through its left factor).**

$$\begin{aligned}&\forall (a, b \in \{1, -1\}^{3})(q : \mathbb{H}(\mathbb{Q})),\;q \neq 0 \Rightarrow\\&\quad [u_{a}q\overline{u_{b}}]\mathcal{A}=[u_{a}][q]\mathcal{A}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets.action_coset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cosets are the sets $x\mathcal{A}$ for $x \in \mathcal{P}$. The gate $(a, b)$ sends the coset $x\mathcal{A}$ to $[u_{a}]x\mathcal{A}$, whatever $b$ is.

Twice $u_{b}$ is an integer quaternion of norm $4$. Its class belongs to $\mathcal{A}$ by `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff`, and so the right factor disappears in the coset.

**Theorem 1.2 (The finest relation respected by the gates).**

$$\begin{aligned}&\forall (\sim : \operatorname{EquivalenceRelation}(\mathcal{P})),\\&\quad (\forall (x \in \mathcal{P})(u \in T_{i}),\;x \sim xu)\\&\quad \land (\forall (a, b \in \{1, -1\}^{3})(q, r \in \mathbb{H}(\mathbb{Q})),\;q \neq 0 \land r \neq 0 \land [q] \sim [r] \Rightarrow [u_{a}q\overline{u_{b}}] \sim [u_{a}r\overline{u_{b}}])\\&\quad \Rightarrow (\forall (x, y \in \mathcal{P}),\;x\mathcal{A}=y\mathcal{A} \Rightarrow x \sim y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets.isLeast_gate_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The relation that calls $x$ and $y$ equivalent when $x\mathcal{A}=y\mathcal{A}$ satisfies both hypotheses itself. The formal statement contains this as well: the relation given by the cosets is the least element of the set of all equivalence relations with the two properties.

Fix a relation with the two properties and consider the classes $u$ with $x \sim xu$ for all $x$. They form a group that contains $T_{i}$. A gate changes $[q]$ and $[q]u$ to classes that differ by the conjugate of $u$ under the right factor $u_{b}$. These rotations by $120$ degrees permute the axes, so the group also contains $T_{j}$ and $T_{k}$. Hence it contains $\mathcal{A}$.

Consequently the information about a rational rotation that survives consists of its behaviour at the primes that leave remainder $3$ on division by $4$. This is made precise in `D5/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets.vertexMap_bijective_equivariant`.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration.cls_mem_axisGroup_iff`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets.action_coset`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/GateCosets.isLeast_gate_invariant`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets.vertexMap_bijective_equivariant`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration](AxisGeneration.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisSubgroup](AxisSubgroup.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](../../../Quantum/AURICOmega/HurwitzGateRelation.md)
