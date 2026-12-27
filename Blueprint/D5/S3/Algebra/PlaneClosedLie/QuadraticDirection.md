# Lie algebras with one quadratic direction

## Abstract

If the double bracket [X, [X, Y]] always stays in the span of X, Y and [X, Y], then bracketing with X satisfies one quadratic equation modulo X. If moreover the constant term of the equation is not zero and three is invertible in the field, then this single element X already determines the shape of the whole Lie algebra.

Let $L$ be a Lie algebra over a field $K$. Its dimension is arbitrary. Two elements $X$ and $Y$ span a plane, which is usually not closed under the bracket. The first element to add is $[X,Y]$. After that the brackets of $X$ and $Y$ with $[X,Y]$ may lead further and further out. This page studies one of the two brackets, for a fixed element $X$ and all $Y$.

In three-space with the cross product, a unit vector $X$ satisfies $X \times (X \times Y)=-Y+\langle X,Y\rangle X$. So bracketing twice with $X$ is multiplication by $-1$, up to a multiple of $X$. This is a quadratic equation for the map $Y \mapsto [X,Y]$. The results below say that the condition on the double bracket always has this form, and that the Lie algebras in which it occurs for one $X$ can be listed.

**Definition 1.1 (An abelian ideal of codimension one).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\forall(t:L)(V:\operatorname{Submodule}(K,L))(p,q:K),\\&\quad \operatorname{IsQuadraticExtension}(t,V,p,q) \Leftrightarrow\\&\quad \quad t \neq 0 \land \operatorname{IsCompl}(Kt,V) \land (\forall u \in V,v \in V,\;[u,v]=0)\\&\quad \quad \land (\forall v \in V,\;[t,v] \in V) \land \forall v \in V,\;[t,[t,v]]=p[t,v]+qv\end{aligned}$$

*Formalization.* `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.IsQuadraticExtension` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{IsCompl}(Kt,V)$ says that $L$ is the direct sum of the line $Kt$ and the subspace $V$. The bracket is zero on $V$, and $t$ acts on $V$ by a linear map that satisfies a quadratic equation. An example is the Lie algebra of the translations and rotations of the plane, where $t$ is a rotation and $V$ consists of the translations.

**Definition 1.2 (Weights one and two).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\forall(t:L)(V,Z:\operatorname{Submodule}(K,L)),\\&\quad \operatorname{IsGradedExtension}(t,V,Z) \Leftrightarrow\\&\quad \quad t \neq 0 \land \operatorname{IsCompl}(Kt,V+Z) \land \operatorname{Disjoint}(V,Z)\\&\quad \quad \land (\forall u \in V,v \in V,\;[u,v] \in Z) \land (\forall x \in V+Z,z \in Z,\;[x,z]=0)\\&\quad \quad \land (\forall v \in V,\;[t,v]=v) \land \forall z \in Z,\;[t,z]=2z\end{aligned}$$

*Formalization.* `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.IsGradedExtension` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Now $L$ is the direct sum of $Kt$, $V$ and $Z$. The element $t$ multiplies $V$ by one and $Z$ by two. The bracket of two elements of $V$ lies in $Z$. The smallest example with a nonzero bracket on $V$ has dimension four, with $V$ of dimension two and $Z$ of dimension one.

**Theorem 1.3 (The coefficients do not depend on the second element).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&\forall(X:L),\\&\quad (\forall(Y:L),\;[X,[X,Y]] \in \operatorname{span}(K,\{X,Y,[X,Y]\}))\\&\quad \Leftrightarrow \exists(p,q:K),\;\forall(Y:L),\;\exists(r:K),\;[X,[X,Y]]=p[X,Y]+qY+rX\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.quadratic_mod_self_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the left the coefficients of the combination may change with $Y$. On the right the coefficients $p$ and $q$ are the same for all $Y$.

The bracket with $X$ acts on the quotient of $L$ by the line $KX$. The left side says that every vector of the quotient lies in an invariant subspace of dimension at most two. Each vector is then annihilated by a polynomial of degree at most two in this linear map. If two vectors needed different polynomials, then a suitable sum of them would need a polynomial of higher degree. So one polynomial works for all vectors. No assumption on the dimension or on the field is needed.

**Theorem 1.4 (One direction determines the shape).**

$$\begin{aligned}&\forall(K,L:\operatorname{Type}),\;[\operatorname{Field}(K)],\;[\operatorname{LieRing}(L)],\;[\operatorname{LieAlgebra}(K,L)],\\&3 \neq 0\;\text{ in} \;K \Rightarrow \forall(X:L)(p,q:K),\;X \neq 0 \Rightarrow q \neq 0 \Rightarrow\\&(\forall(Y:L),\;\exists(r:K),\;[X,[X,Y]]=p[X,Y]+qY+rX) \Rightarrow\\&\quad (\exists(V:\operatorname{Submodule}(K,L)),\;\operatorname{IsQuadraticExtension}(X,V,p,q))\\&\quad \lor (p \neq 0 \land 9q=-2p^{2} \land \exists(V,Z:\operatorname{Submodule}(K,L)),\;\operatorname{IsGradedExtension}(\frac{3}{p}X,V,Z))\\&\quad \lor (p=0 \land \exists(b:\operatorname{Basis}(\operatorname{Fin}(3),K,L))(\omega:K),\;\omega \neq 0 \land b_{2}=\omega X\\&\quad \quad \land [b_{0},b_{1}]=b_{2} \land [b_{1},b_{2}]=-\omega qb_{0} \land [b_{2},b_{0}]=\omega b_{1})\\&\quad \lor (2=0\;\text{ in} \;K \land \exists(b:\operatorname{Basis}(\operatorname{Fin}(3),K,L))(a:K),\;a \neq 0 \land b_{2}=X\\&\quad \quad \land [b_{0},b_{1}]=b_{2} \land [b_{2},b_{0}]=ab_{0} \land [b_{2},b_{1}]=ab_{1})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only one element $X$ is examined. The conclusion describes all brackets of $L$. In the last two cases $L$ has dimension three, although nothing was assumed about the dimension. The fourth case occurs only if $1+1=0$ in $K$.

The idea is easiest to see when the polynomial $T^{2}-pT-q$ has two different roots $\lambda$ and $\mu$ in $K$. Neither is zero, because $q \neq 0$. Then $L$ is the sum of the line $KX$ and of the spaces on which $X$ acts by $\lambda$ and by $\mu$. The bracket of two elements with factors $\alpha$ and $\beta$ has the factor $\alpha+\beta$. If this number is none of $\lambda$, $\mu$ and $0$, then the bracket is zero.

The sum $\lambda+\mu$ equals neither root. If it is not zero, the two spaces commute with each other. A double such as $2\lambda$ can be the other root. This gives the second case, where the roots have the ratio one to two and $9q=-2p^{2}$. Otherwise all brackets vanish and the first case holds. If $\lambda+\mu=0$, then $p=0$ and the brackets of the complement are multiples of $X$. The Jacobi identity allows a nonzero multiple only if the complement has dimension two. This is the third case.

If $2=0$ in $K$, then $2\lambda=0$, so two elements of the same space may have a bracket that is a nonzero multiple of $X$. Again the complement has dimension two. If some element $u$ of the complement has a bracket $[X,u]$ outside the span of $X$ and $u$, the third case results. Otherwise $X$ multiplies the complement by one number $a$, and this is the fourth case.

The fourth case cannot be left out. Over the field with two elements take the basis $X,u,v$ with $[X,u]=u$, $[X,v]=v$ and $[u,v]=X$. Then $p=0$ and $q=1$, so the second case is excluded. In the first case two elements of a complement of $KX$ would commute, but $[u+\alpha X,v+\beta X]=X+\alpha v-\beta u$ is never zero. In the third case $[X,b_{0}]$ would lie outside the span of $X$ and $b_{0}$, but here $[X,Y]-Y$ is a multiple of $X$ for every $Y$.

That $3$ is invertible is used when the two roots are compared. For $3=0$ the double $2\lambda$ equals $-\lambda$. The elements with factor $\lambda$ can then have nonzero brackets in the space with factor $-\lambda$ and the other way round, and Lie algebras of larger dimension appear.

## References

- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.IsGradedExtension`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.IsQuadraticExtension`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.quadratic_mod_self_iff`
- Truth anchor: `D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction`
