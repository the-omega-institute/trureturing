# Distances between quaternion lattices

## Abstract

In the graph of quaternion lattices over the p-adic numbers a primitive integer quaternion moves the standard vertex by the exponent of p in its norm.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

Fix a prime $p$. Two integers are close to each other in the $p$-adic sense when their difference is divisible by a high power of $p$. The field $\mathbb{Q}_{p}$ is the completion of the rational numbers for this distance, and $\mathbb{Z}_{p}$ is the ring of $p$-adic integers inside it. The quaternions with coordinates in $\mathbb{Z}_{p}$ form the lattice $L=\mathbb{H}(\mathbb{Z}_{p})$ in the four-dimensional space $\mathbb{H}(\mathbb{Q}_{p})$.

For an invertible quaternion $g$ over $\mathbb{Q}_{p}$ the set $gL=\{gz \mid z \in L\}$ is again a lattice. Two lattices are called homothetic when one is a multiple of the other by a nonzero number in $\mathbb{Q}_{p}$. The homothety class of $gL$ is written $\langle gL \rangle$, the set of these classes is $V_{p}$, and $v_{p}=\langle L \rangle$ is the standard class.

The classes in $V_{p}$ are the vertices of a graph. Two of them are joined when one lattice can be scaled to lie strictly between the other lattice and its multiple by $p$. For lattices in the plane $\mathbb{Q}_{p}^{2}$ the same rule defines the Bruhat-Tits tree, in which every vertex has $p+1$ neighbours. For odd $p$ the ring of quaternions over $\mathbb{Q}_{p}$ is isomorphic to the ring of matrices with two rows and two columns. For $p=2$ every nonzero quaternion over $\mathbb{Q}_{p}$ is invertible.

**Definition 1.1 (Lattices between a lattice and its multiple).**

$$\begin{aligned}&\forall (p : \mathbb{N})(x, y \in V_{p}),\;\operatorname{prime}(p) \Rightarrow (E(x, y) \Leftrightarrow\\&\quad \exists (g, h \in \mathbb{H}(\mathbb{Q}_{p})^{\times}),\;x=\langle g\mathbb{H}(\mathbb{Z}_{p}) \rangle \land y=\langle h\mathbb{H}(\mathbb{Z}_{p}) \rangle\\&\quad \quad \land pg\mathbb{H}(\mathbb{Z}_{p}) \subset h\mathbb{H}(\mathbb{Z}_{p}) \land h\mathbb{H}(\mathbb{Z}_{p}) \subset g\mathbb{H}(\mathbb{Z}_{p}))\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.LatticeAdj` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Cameron Franc, Marc Masdeu (2014). *Computing fundamental domains for the Bruhat-Tits tree for GL2(Qp), p-adic automorphic forms, and the canonical embedding of Shimura curves*. DOI: [10.1112/S1461157013000235](https://doi.org/10.1112/S1461157013000235). URL: <https://arxiv.org/abs/1201.0356>.

*Commentary.*

Both inclusions are strict. The same condition for lattices in the plane is used by Franc and Masdeu, Computing fundamental domains for the Bruhat-Tits tree, Section 2.1.

**Definition 1.2 (The graph of lattice classes).**

$$\begin{aligned}&\forall (p : \mathbb{N})(x, y \in V_{p}),\;\operatorname{prime}(p) \Rightarrow\\&\quad (\operatorname{Joined}(x, y) \Leftrightarrow E(x, y) \lor E(y, x))\end{aligned}$$

*Formalization.* `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.latticeGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The edges have no direction.

**Theorem 1.3 (The distance formula).**

$$\begin{aligned}&\forall (p : \mathbb{N}),\;\operatorname{prime}(p) \Rightarrow \operatorname{Connected}(V_{p})\\&\quad \land (\forall (q : \mathbb{H}(\mathbb{Z})),\;\operatorname{Primitive}(q) \Rightarrow \operatorname{d}(v_{p}, [q] \cdot v_{p})=\operatorname{v}_{p}(\operatorname{N}(q)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.connected_and_dist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cameron Franc, Marc Masdeu (2014). *Computing fundamental domains for the Bruhat-Tits tree for GL2(Qp), p-adic automorphic forms, and the canonical embedding of Shimura curves*. DOI: [10.1112/S1461157013000235](https://doi.org/10.1112/S1461157013000235). URL: <https://arxiv.org/abs/1201.0356>.

*Commentary.*

The distance $\operatorname{d}$ is the smallest number of edges of a path, and $\operatorname{v}_{p}(n)$ is the exponent of the prime $p$ in the integer $n$. The class $[q] \cdot v_{p}$ is the class of $q\mathbb{H}(\mathbb{Z}_{p})$, and primitive means that the coordinates of $q$ have no common factor. For $p=3$ the quaternion $1+i+j$ moves $v_{3}$ to a neighbour. The quaternion $3+2i+4j-4k$ of norm $45$ moves it to distance $2$.

A path of the stated length is obtained by splitting off factors of norm $p$, which exist by `D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff`. For the other inequality choose a representative of each class whose coordinates lie in $\mathbb{Z}_{p}$ and are not all divisible by $p$. Along an edge the exponent of $p$ in the norm of this representative changes by at most $1$.

The graph is connected because every class has the form $[q] \cdot v_{p}$ for some integer quaternion $q$. This follows from the density of the rational numbers in $\mathbb{Q}_{p}$.

For lattices in the plane the distance formula is a standard property of the Bruhat-Tits tree. The theorem does not assert that the graph has no cycles or that every vertex has $p+1$ neighbours. For $p=2$ all distances from $v_{2}$ are at most $2$, because the norm of a primitive integer quaternion is not divisible by $8$.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.LatticeAdj`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.connected_and_dist`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.latticeGraph`
- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration](AxisGeneration.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeVertices](LatticeVertices.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors](PrimeNormFactors.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
