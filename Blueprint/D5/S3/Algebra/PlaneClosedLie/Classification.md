# Lie algebras in which every plane closes up after one bracket

## Abstract

In three-space with the cross product, any two vectors together with their product span a space that is closed under the product. All Lie algebras with this property are determined, in every dimension and over every field in which three is invertible.

Take two elements $X$ and $Y$ of a Lie algebra $L$ over a field $K$. The span of $X$, $Y$ and $[X,Y]$ is the first candidate for a subalgebra that contains both. In three-space with the cross product it always is one. In most Lie algebras it is not, because $[X,[X,Y]]$ leads out of it. The question is in which Lie algebras this span is a subalgebra for all $X$ and $Y$.

**Definition 1.1 (Plane-closed Lie algebras).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\quad \operatorname{PlaneClosed}(K,L) \Leftrightarrow \forall(X,Y:L),\;\exists(S:\operatorname{LieSubalgebra}(K,L)),\;S=\operatorname{span}(K,\{X,Y,[X,Y]\})\end{aligned}$$

*Formalization.* `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In an abelian Lie algebra the bracket $[X,Y]$ is zero and every subspace is a subalgebra, so abelian Lie algebras are plane-closed. The same is true when all double brackets vanish.

**Definition 1.2 (The three-dimensional algebras).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\forall(\alpha,\beta:K),\\&\quad \operatorname{IsThreeDimensionalSimple}(K,L,\alpha,\beta) \Leftrightarrow \alpha \neq 0 \land \beta \neq 0 \land \exists(b:\operatorname{Basis}(\operatorname{Fin}(3),K,L)),\\&\quad \quad [b_{0},b_{1}]=b_{2} \land [b_{1},b_{2}]=\alpha b_{0} \land [b_{2},b_{0}]=\beta b_{1}\end{aligned}$$

*Formalization.* `D5/S3/Algebra/PlaneClosedLie/Classification.IsThreeDimensionalSimple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For $\alpha=\beta=1$ these are the rules of the cross product. Such an algebra is spanned by its brackets. It is therefore simple, because a Lie algebra of dimension one or two is never spanned by its brackets. Conversely, every three-dimensional Lie algebra that is spanned by its brackets has a basis of this form. The numbers $\alpha$ and $\beta$ depend on the basis.

**Theorem 1.3 (Equivalent forms).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\quad (\operatorname{PlaneClosed}(K,L)\\&\quad \quad \Leftrightarrow (\forall(X,Y:L),\;[X,[X,Y]] \in \operatorname{span}(K,\{X,Y,[X,Y]\}))\\&\quad \quad \Leftrightarrow (\forall(X,Y:L),\;\operatorname{rank}(K,\operatorname{lieSpan}(K,L,\{X,Y\})) \leq 3))\\&\quad \land (3 \neq 0\;\text{ in} \;K \Rightarrow\\&\quad \quad (\operatorname{PlaneClosed}(K,L) \Leftrightarrow \forall(U:\operatorname{Submodule}(K,L)),\;\exists(S:\operatorname{LieSubalgebra}(K,L)),\\&\quad \quad \quad S=U+\operatorname{span}(K,\{[X,Y] \mid X \in U,Y \in U\})))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second condition is the shortest. By exchanging $X$ and $Y$ it also controls the bracket of $Y$ with $[X,Y]$. In the third condition $\operatorname{lieSpan}(K,L,\{X,Y\})$ is the smallest subalgebra that contains $X$ and $Y$. So the property says that two elements never generate more than three dimensions.

The last condition is a statement about subspaces $U$ of any dimension. Adding the brackets of its elements once is enough to obtain a subalgebra. For this one needs $[X,[Y,Z]]$ for three elements of $U$. The second condition says that this expression vanishes modulo the candidate space when two of the three elements agree. It therefore changes sign when two of them are exchanged, and the Jacobi identity says that three times the expression is zero. This is where three has to be invertible.

**Theorem 1.4 (The list).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&3 \neq 0\;\text{ in} \;K \Rightarrow (\operatorname{PlaneClosed}(K,L) \Leftrightarrow\\&\quad (\forall(X,Y,Z:L),\;[X,[Y,Z]]=0)\\&\quad \lor (\exists(t:L)(V:\operatorname{Submodule}(K,L))(p,q:K),\;\operatorname{IsQuadraticExtension}(t,V,p,q))\\&\quad \lor (\exists(t:L)(V,Z:\operatorname{Submodule}(K,L)),\;\operatorname{IsGradedExtension}(t,V,Z))\\&\quad \lor (\exists(\alpha,\beta:K),\;\operatorname{IsThreeDimensionalSimple}(K,L,\alpha,\beta)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_iff_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Omer Cantor, Urban Jezernik, and Andoni Zozaya (2025). *Two-generation of traceless matrices over finite fields*. DOI: [10.1016/j.laa.2025.02.023](https://doi.org/10.1016/j.laa.2025.02.023). URL: <https://arxiv.org/abs/2404.11240>.

*Commentary.*

The conditions $\operatorname{IsQuadraticExtension}$ and $\operatorname{IsGradedExtension}$ are defined in `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection`. In the first kind $L$ is a line $Kt$ plus an abelian ideal on which $t$ acts by a quadratic equation. In the second kind $L$ is $Kt$ plus two spaces on which $t$ acts by one and by two. All algebras of the first three kinds are solvable. The only others have dimension three. If $1+1=0$ in $K$, the list is the same, with zero in place of two.

For the proof, every element $X$ gives a quadratic equation with coefficients $p$ and $q$. If some $X$ has $q \neq 0$, then the shape of $L$ follows from this one element. `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction` Otherwise $q=0$ for all $X$. Then either all double brackets vanish, or some $t$ satisfies $[t,[t,v]]=[t,v]$ modulo $t$ for all $v$. In this case $L$ is the sum of the line $Kt$, of elements that $t$ multiplies by one, and of elements that commute with $t$. The brackets between these spaces are found with the Jacobi identity and with the condition on spans.

Three must be invertible. For $3=0$ take the $3 \times 3$ matrices of trace zero. They contain the multiples of the unit matrix, and the quotient by these is a Lie algebra of dimension seven. In this quotient $[[x,y],y]=-\operatorname{tr}(y^{2})x+\operatorname{tr}(xy)y$ for all $x$ and $y$. So it is plane-closed, but it is not in the list.

**Theorem 1.5 (With an invariant form).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&2 \neq 0\;\text{ in} \;K \Rightarrow 3 \neq 0\;\text{ in} \;K \Rightarrow \forall(B:\operatorname{BilinForm}(K,L)),\\&(\forall(x:L),\;(\forall(y:L),\;B(x,y)=0) \Rightarrow x=0) \Rightarrow (\forall(x,y,z:L),\;B([x,y],z)=-B(y,[x,z])) \Rightarrow\\&\quad (\operatorname{PlaneClosed}(K,L) \Leftrightarrow (\forall(X,Y,Z:L),\;[X,[Y,Z]]=0) \lor \exists(\alpha,\beta:K),\;\operatorname{IsThreeDimensionalSimple}(K,L,\alpha,\beta))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_iff_of_invariantForm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An invariant form is a bilinear form for which the bracket with $x$ is skew. The Killing form of a semisimple Lie algebra is an example. The first hypothesis says that no nonzero vector is orthogonal to everything on the left. Symmetry is not needed, and the dimension is arbitrary.

Such a form rules out the two middle entries of the list, unless all double brackets vanish. Suppose $L$ is the sum of a line $Kt$ and an abelian ideal $V$. For $v$ and $w$ in $V$ the invariance gives $B([t,v],w)=B(t,[v,w])=0$ and $B([t,v],t)=-B(v,[t,t])=0$. So $[t,v]$ is orthogonal to everything and is zero, which means that $L$ is abelian. In the other entry the same computation gives $2z=[t,z]=0$ for all $z$ in $Z$. Because two is invertible, $Z$ is zero, and what remains is of the first kind.

Both two and three have to be invertible. For $2=0$ take the basis $t,u,v,z$ with $[t,u]=u$, $[t,v]=v$, $[u,v]=z$ and $z$ commuting with everything. The symmetric form with $B(t,z)=B(u,v)=1$ and with zero on the other pairs of basis vectors is invariant, and no nonzero vector is orthogonal to everything. The algebra is plane-closed, but $[t,[t,u]]=u$ and the dimension is four. For $3=0$ take the algebra of dimension seven from the preceding theorem with the form $B(x,y)=\operatorname{tr}(xy)$.

## References

- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.IsThreeDimensionalSimple`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_iff_classification`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_iff_of_invariantForm`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_tfae`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction`
- Dependency: [D5/S3/Algebra/PlaneClosedLie/QuadraticDirection](QuadraticDirection.md)
- Narrative reference: [D5/S3/Algebra/PlaneClosedLie/QuadraticDirection](QuadraticDirection.md)
