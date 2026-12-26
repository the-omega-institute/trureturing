# Linear systems coupled along an involution

## Abstract

The dimension of the solution space of a linear system that couples coordinates in pairs.

Consider finitely many unknowns arranged in pairs, and one equation for each unknown that involves only this unknown and its partner. Each pair gives a system of two equations in two unknowns. It has only the zero solution when its determinant is nonzero, a line of solutions when the determinant vanishes and some coefficient does not, and a plane of solutions when all four coefficients vanish. The theorem states the resulting dimension without choosing representatives of the pairs.

**Theorem 1.1 (Dimension of the solution space).**

$$\forall \varphi : V \to F^{S} \operatorname{linear} \operatorname{and} \operatorname{bijective}, \quad \forall \tau : S \to S, \quad \forall A, B : S \to F, \quad \forall K \subseteq V \operatorname{subspace}, \quad (\forall k, \quad \tau(\tau(k)) = k) \land (\forall k, \quad \tau(k) \neq k) \land (\forall x \in V, \quad x \in K \iff \forall k, \quad A_{k} \varphi(x)_{k} + B_{k} \varphi(x)_{\tau(k)} = 0) \implies 2 \operatorname{dim} K = \lvert \{ k \in S \mid A_{k} A_{\tau(k)} = B_{k} B_{\tau(k)} \} \rvert + \lvert \{ k \in S \mid A_{k} = B_{k} = A_{\tau(k)} = B_{\tau(k)} = 0 \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks.two_mul_finrank_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $S$ is a finite set, $F$ is a field and $V$ is a vector space over $F$ with coordinates indexed by $S$ through $\varphi$. The condition $A_{k} A_{\tau(k)} = B_{k} B_{\tau(k)}$ is the vanishing of the determinant for the pair of $k$. Both conditions are symmetric in $k$ and $\tau(k)$, so each set on the right is a union of pairs. A pair whose four coefficients vanish belongs to both sets. If every $A_{k}$ is nonzero, the second set is empty.

The map $\tau$ must not have fixed points. For one index $k$ with $\tau(k) = k$ and $A_{k} = B_{k} = 1$ over the rational numbers, the equation is $2 x = 0$. The left side is $0$ and the right side is $1$.

Restricting a solution to the two coordinates of every pair identifies $K$ with the product of the solution spaces of the pairs. A pair contributes $0$, $1$ or $2$ to the dimension in the three cases above. Each pair has two members in $S$, which gives the factor $2$ on the left.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks.two_mul_finrank_eq_card`
