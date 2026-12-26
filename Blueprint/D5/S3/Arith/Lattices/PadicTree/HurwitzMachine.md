# The quaternion machine on a tree

## Abstract

At an odd prime a state of the quaternion machine determines a vertex of a tree and an integer, and these two determine which rules fire and when the machine halts; a rule moves the vertex by a tree automorphism, and whether it applies depends on an overlap of two root paths.

A rational quaternion is a sum $a+bi+cj+dk$ with rational coefficients, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its conjugate $\overline{x}$ has the opposite signs at $i$, $j$ and $k$, and its reduced norm $\operatorname{N}(x)=x\overline{x}=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The Hurwitz order $\mathcal{H}$ is the ring of quaternions whose four coefficients are all integers or all halves of odd integers, and $\mathcal{H}[1/p]$ is the ring of quaternions that some power of $p$ carries into $\mathcal{H}$.

A program $Q$ is a finite list of quaternions. One step of the machine multiplies the state on the right by the first entry of $Q$ for which the product lies in $\mathcal{H}$, and the machine halts when no entry does. The number of steps from $\psi$ is written $\operatorname{time}(\operatorname{step}_{Q}, \psi)$, as in `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime`.

Let $\varphi$ be an integral splitting at a prime $p$, that is, a ring homomorphism to the two by two matrices over $\mathbb{Q}_{p}$ that makes Hurwitz quaternions integral. Such maps exist exactly at the odd primes. The tree $\operatorname{T}_{p}$ has as vertices the lattices in $\mathbb{Q}_{p}^{2}$ up to scaling, and its root $o_{p}$ is the class of $\mathbb{Z}_{p}^{2}$. The height $\operatorname{h}_{p}(x)$ is the exponent of $p$ in the norm of $x$, and the content $\operatorname{c}_{p}(x)$ is the largest $c$ for which $p^{-c}x$ lies in $\mathcal{H}$.

**Definition 1.1 (The vertex of a quaternion).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p})))(x : \mathbb{H}(\mathbb{Q})),\;\operatorname{v}_{\varphi}(x)=\operatorname{vert}(\varphi(x))\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $x \neq 0$ this is the class of the lattice $\mathbb{Z}_{p}^{2}\varphi(x)$.

**Definition 1.2 (The automorphism of a quaternion).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p})))(q : \mathbb{H}(\mathbb{Q})^{\times})(\Lambda : \operatorname{Lat}_{p}),\;\operatorname{g}_{q}([\Lambda])=[\Lambda\varphi(q)]\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.treeMul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every nonzero quaternion acts on the tree through its matrix.

**Definition 1.3 (The rule that fires).**

$$\begin{aligned}&\forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q})))(\psi : \mathbb{H}(\mathbb{Q})),\\&\quad ((\forall q \in Q,\;\neg (\psi q \in \mathcal{H})) \Rightarrow \operatorname{fired}_{Q}(\psi)=\operatorname{none})\\&\quad \land (\forall (A, B : \operatorname{List}(\mathbb{H}(\mathbb{Q})))(q : \mathbb{H}(\mathbb{Q})),\;Q=A+[q]+B \land (\forall r \in A,\;\neg (\psi r \in \mathcal{H})) \land \psi q \in \mathcal{H}\\&\quad \quad \Rightarrow \operatorname{fired}_{Q}(\psi)=\operatorname{some}(\lvert A \rvert))\end{aligned}$$

*Formalization.* `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.firedRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The plus sign joins lists, and $\lvert A \rvert$ is the length of $A$. So positions in the program are counted from zero.

**Theorem 1.4 (Height, content and distance).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \Rightarrow \forall (x : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H}[1/p] \Rightarrow x \neq 0 \Rightarrow\\&\quad \operatorname{dist}_{\operatorname{T}_{p}}(o_{p}, \operatorname{v}_{\varphi}(x))=\operatorname{h}_{p}(x)-2\operatorname{c}_{p}(x)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.dist_rootVertex_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all powers of $p$ are divided out of $x$, then the height that remains is the distance of its vertex from the root.

**Theorem 1.5 (How the content changes under multiplication).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \Rightarrow \forall (\psi : \mathbb{H}(\mathbb{Q})),\;\psi \in \mathcal{H}[1/p] \Rightarrow \psi \neq 0 \Rightarrow \forall (q : \mathbb{H}(\mathbb{Q})^{\times}),\;q \in \mathcal{H}[1/p] \Rightarrow\\&\quad \operatorname{v}_{\varphi}(\psi q)=\operatorname{g}_{q}(\operatorname{v}_{\varphi}(\psi))\\&\quad \land \operatorname{c}_{p}(\psi q)=\operatorname{c}_{p}(\psi)+\operatorname{c}_{p}(q)+\operatorname{common}_{\operatorname{T}_{p},o_{p}}(\operatorname{v}_{\varphi}(\psi), \operatorname{g}_{q}^{-1}(o_{p}))\\&\quad \land (\psi q \in \mathcal{H} \Leftrightarrow -\operatorname{c}_{p}(q)-\operatorname{common}_{\operatorname{T}_{p},o_{p}}(\operatorname{v}_{\varphi}(\psi), \operatorname{g}_{q}^{-1}(o_{p})) \leq \operatorname{c}_{p}(\psi))\\&\quad \land (-\operatorname{c}_{p}(q) \leq \operatorname{c}_{p}(\psi) \Rightarrow \forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q}))),\;\operatorname{step}_{[q]+Q}(\psi)=\operatorname{some}(\psi q))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.content_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number $\operatorname{common}_{\operatorname{T}_{p},o_{p}}(v, a)$ counts the edges shared by the paths from the root to $v$ and to $a$. Heights add up under multiplication, but contents do not. The product may be divisible by a higher power of $p$ than its factors suggest, and the overlap measures the surplus.

By the previous theorem $2\operatorname{c}_{p}(\psi q)$ is the height of $\psi q$ minus the distance from the root to $\operatorname{g}_{q}(\operatorname{v}_{\varphi}(\psi))$. Apply $\operatorname{g}_{q}^{-1}$ to this distance. It becomes the distance between $\operatorname{v}_{\varphi}(\psi)$ and $\operatorname{g}_{q}^{-1}(o_{p})$, which is the sum of the two distances from the root minus twice the overlap.

The third line says when the rule $q$ applies. By the last line, the first rule of a program always applies at a state whose content is large enough.

**Theorem 1.6 (The choice of a rule needs finitely many edges).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \Rightarrow\\&\quad \forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q}))),\;(\forall q \in Q,\;q \in \mathcal{H}[1/p] \land q \neq 0) \Rightarrow\\&\quad \forall (M : \mathbb{Z})(R : \mathbb{N}),\;(\forall q \in Q,\;-\operatorname{c}_{p}(q) \leq M) \Rightarrow (\forall q \in Q,\;\operatorname{h}_{p}(q)-2\operatorname{c}_{p}(q) \leq R) \Rightarrow\\&\quad \forall (x, y : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H}[1/p] \Rightarrow x \neq 0 \Rightarrow y \in \mathcal{H}[1/p] \Rightarrow y \neq 0 \Rightarrow \operatorname{min}(\operatorname{c}_{p}(x), M)=\operatorname{min}(\operatorname{c}_{p}(y), M) \Rightarrow\\&\quad \forall (P : \operatorname{Path}(o_{p}, \operatorname{v}_{\varphi}(x)))(S : \operatorname{Path}(o_{p}, \operatorname{v}_{\varphi}(y))),\\&\quad \quad (\forall (k : \mathbb{N}),\;k \leq R \Rightarrow P(k)=S(k)) \Rightarrow \operatorname{fired}_{Q}(x)=\operatorname{fired}_{Q}(y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.firedRule_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The paths run in the tree $\operatorname{T}_{p}$, and $P(k)$ is the vertex that $P$ reaches after $k$ edges, or its last vertex if $P$ is shorter. The constants $M$ and $R$ depend only on the program. To choose the rule, the machine needs the content up to the bound $M$ and the first $R$ edges of the path from the root to the vertex of the state.

One can picture the path as a stored word of which only a beginning of bounded length is read, next to one counter that is read only up to a bound.

**Theorem 1.7 (Vertex and content determine the run).**

$$\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p}))),\;\operatorname{Integral}(\varphi) \Rightarrow\\&\quad \forall (Q : \operatorname{List}(\mathbb{H}(\mathbb{Q}))),\;(\forall q \in Q,\;q \in \mathcal{H}[1/p] \land q \neq 0) \Rightarrow \forall (x, y : \mathbb{H}(\mathbb{Q})),\;x \in \mathcal{H}[1/p] \Rightarrow x \neq 0 \Rightarrow y \in \mathcal{H}[1/p] \Rightarrow y \neq 0 \Rightarrow\\&\quad \operatorname{v}_{\varphi}(x)=\operatorname{v}_{\varphi}(y) \Rightarrow \operatorname{c}_{p}(x)=\operatorname{c}_{p}(y) \Rightarrow\\&\quad \quad (\forall (n : \mathbb{N}),\;\operatorname{trace}_{Q}(n, x)=\operatorname{trace}_{Q}(n, y)) \land \operatorname{time}(\operatorname{step}_{Q}, x)=\operatorname{time}(\operatorname{step}_{Q}, y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.run_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{trace}_{Q}(n, x)$ is $\operatorname{none}$ if the machine makes fewer than $n$ steps from $x$. Otherwise it is the triple of the vertex, the content and the fired rule of the state $z$ after $n$ steps, in symbols

$$
\begin{aligned}&\forall (p : \mathbb{N})[\operatorname{Fact}(\operatorname{Prime}(p))](\varphi : \operatorname{RingHom}(\mathbb{H}(\mathbb{Q}), \operatorname{Mat}_{2}(\mathbb{Q}_{p})))(Q : \operatorname{List}(\mathbb{H}(\mathbb{Q})))(n : \mathbb{N})(x : \mathbb{H}(\mathbb{Q})),\\&\quad (\operatorname{run}_{Q}(n, x)=\operatorname{none} \Rightarrow \operatorname{trace}_{Q}(n, x)=\operatorname{none})\\&\quad \land \forall (z : \mathbb{H}(\mathbb{Q})),\;\operatorname{run}_{Q}(n, x)=\operatorname{some}(z) \Rightarrow \operatorname{trace}_{Q}(n, x)=\operatorname{some}(\operatorname{v}_{\varphi}(z), \operatorname{c}_{p}(z), \operatorname{fired}_{Q}(z))\end{aligned}
$$

So the machine may be viewed as a machine whose states are pairs of a vertex and an integer. By the previous theorems one step moves the vertex by an automorphism and changes the integer by an explicit amount.

## References

- Truth anchor: `D5/S0/Computability/SinglePrimeQuaternion/Machine.haltingTime`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.content_mul`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.dist_rootVertex_vertex`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.firedRule`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.firedRule_congr`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.run_congr`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.treeMul`
- Truth anchor: `D5/S3/Arith/Lattices/PadicTree/HurwitzMachine.vertex`
- Dependency: [D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting](HurwitzSplitting.md)
