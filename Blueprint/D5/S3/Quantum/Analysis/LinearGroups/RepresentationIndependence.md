# A homomorphism of groups induces one of the Lie algebras

## Abstract

The Lie algebra of a locally compact group can be computed in any faithful continuous representation by invertible elements of a Banach algebra. A continuous homomorphism between two such groups induces exactly one homomorphism of these Lie algebras that is compatible with the exponentials. In particular two representations of one group give isomorphic Lie algebras.

The rotations of the plane can be written as complex numbers of length one or as real $2 \times 2$ matrices. The curves $t \mapsto e^{it}$ and $t \mapsto \operatorname{exp}(tJ)$, where $J$ is the rotation by a right angle, describe the same motion. The generators $i$ and $J$ correspond to each other, although they lie in different algebras. This page shows that such a correspondence always exists and is unique. It also exists for a homomorphism between two different groups.

Let $G$ be a locally compact group and let $\rho$ be a continuous injective homomorphism from $G$ into the group $A^{ \times }$ of invertible elements of a real Banach algebra $A$. An element $X$ of $A$ is a generator if the curve $t \mapsto \operatorname{exp}(tX)$ comes from a continuous curve in $G$. The generators form a real Lie algebra $\operatorname{Lie}(\rho)$ with the bracket $[X,Y]=XY-YX$. `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra`

**Theorem 1.1 (Exactly one homomorphism of Lie algebras).**

$$\begin{aligned}&\forall(G,H:\operatorname{Type}),\;[\operatorname{TopologicalSpace}(G)],\;[\operatorname{Group}(G)],\;[\operatorname{IsTopologicalGroup}(G)],\;[\operatorname{LocallyCompactSpace}(G)],\\&\quad [\operatorname{TopologicalSpace}(H)],\;[\operatorname{Group}(H)],\;[\operatorname{IsTopologicalGroup}(H)],\;[\operatorname{LocallyCompactSpace}(H)],\\&\forall(A,C:\operatorname{Type}),\;[\operatorname{NormedRing}(A)],\;[\operatorname{NormedAlgebra}(\mathbb{R},A)],\;[\operatorname{CompleteSpace}(A)],\\&\quad [\operatorname{NormedRing}(C)],\;[\operatorname{NormedAlgebra}(\mathbb{R},C)],\;[\operatorname{CompleteSpace}(C)],\\&\forall(\varphi:\operatorname{Hom}(G,H)),\;\operatorname{Continuous}(\varphi) \Rightarrow\\&\forall(\rho:\operatorname{Hom}(G,A^{ \times })),\;\operatorname{Continuous}(\rho) \Rightarrow \operatorname{Injective}(\rho) \Rightarrow\\&\forall(\sigma:\operatorname{Hom}(H,C^{ \times })),\;\operatorname{Continuous}(\sigma) \Rightarrow \operatorname{Injective}(\sigma) \Rightarrow\\&\quad \exists!(f:\operatorname{Hom}(\operatorname{Lie}(\rho),\operatorname{Lie}(\sigma))),\;\forall(X:\operatorname{Lie}(\rho))(g:G),\\&\quad \quad \rho(g)=\operatorname{exp}(X) \Rightarrow \sigma(\varphi(g))=\operatorname{exp}(f(X))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_hom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Kirillov, Jr. (2008). *An Introduction to Lie Groups and Lie Algebras*. DOI: [10.1017/CBO9780511755156](https://doi.org/10.1017/CBO9780511755156). URL: <https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf>.

*Commentary.*

Between Lie algebras $\operatorname{Hom}$ means the homomorphisms of real Lie algebras. The condition on $f$ says that $\varphi$ sends the group element with the exponential $\operatorname{exp}(X)$ to the one with the exponential $\operatorname{exp}(f(X))$. It also holds for $tX$ with any real number $t$, so $\varphi$ carries the curve of $X$ to the curve of $f(X)$. The algebras $A$ and $C$ may have infinite dimension.

For Lie groups this is the classical fact that a homomorphism of groups induces one of the Lie algebras. The statement here assumes only local compactness and allows Banach algebras.

For the proof take a generator $X$ of $\operatorname{Lie}(\rho)$ and its curve $\gamma$ in $G$. The curve $t \mapsto \sigma(\varphi(\gamma(t)))$ is continuous and turns sums of times into products. Such a curve in a Banach algebra always has the form $\operatorname{exp}(tY)$. It is differentiable because an integral of it over a short interval is invertible. This gives $f(X)=Y$.

To see that $f$ respects sums and brackets, consider the representation $g \mapsto (\rho(g),\sigma(\varphi(g)))$ of $G$ in the product algebra $A \times C$. Its generators are the pairs $(X,f(X))$, and they form a Lie algebra. Both projections are homomorphisms, so $f$ is one as well. Uniqueness holds because $Y$ is the derivative of $\operatorname{exp}(tY)$ at zero.

**Theorem 1.2 (The Lie algebra does not depend on the representation).**

$$\begin{aligned}&\forall(G:\operatorname{Type}),\;[\operatorname{TopologicalSpace}(G)],\;[\operatorname{Group}(G)],\;[\operatorname{IsTopologicalGroup}(G)],\;[\operatorname{LocallyCompactSpace}(G)],\\&\forall(A,C:\operatorname{Type}),\;[\operatorname{NormedRing}(A)],\;[\operatorname{NormedAlgebra}(\mathbb{R},A)],\;[\operatorname{CompleteSpace}(A)],\\&\quad [\operatorname{NormedRing}(C)],\;[\operatorname{NormedAlgebra}(\mathbb{R},C)],\;[\operatorname{CompleteSpace}(C)],\\&\forall(\rho:\operatorname{Hom}(G,A^{ \times })),\;\operatorname{Continuous}(\rho) \Rightarrow \operatorname{Injective}(\rho) \Rightarrow\\&\forall(\sigma:\operatorname{Hom}(G,C^{ \times })),\;\operatorname{Continuous}(\sigma) \Rightarrow \operatorname{Injective}(\sigma) \Rightarrow\\&\quad \exists!(e:\operatorname{Lie}(\rho) \sim \operatorname{Lie}(\sigma)),\;\forall(X:\operatorname{Lie}(\rho))(g:G),\\&\quad \quad \rho(g)=\operatorname{exp}(X) \Leftrightarrow \sigma(g)=\operatorname{exp}(e(X))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Kirillov, Jr. (2008). *An Introduction to Lie Groups and Lie Algebras*. DOI: [10.1017/CBO9780511755156](https://doi.org/10.1017/CBO9780511755156). URL: <https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf>.

*Commentary.*

The sign $\sim$ means an isomorphism of real Lie algebras. The condition on $e$ says that $X$ and $e(X)$ have the same exponential in $G$. In the example above $e$ sends $i$ to $J$.

This is the preceding theorem for the identity of $G$. It gives homomorphisms in both directions. By uniqueness both composites are the identity, so each is the inverse of the other.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_equiv`
- Truth anchor: `D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence.existsUnique_generatorSubalgebra_hom`
- Dependency: [D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators](OneParameterGenerators.md)
