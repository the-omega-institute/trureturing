# Counting Real Summands through Complex Constituents

## Abstract

The number of irreducible real summands of a permutation representation, and the multiplicities of the complex ones, are computed from characters and types.

Let a group G act on a finite set Y. The number l(G,Y) of irreducible summands of the real permutation representation R^Y is the largest visible dimension of a real symmetric matrix with this symmetry when the action is transitive. Tables of representations usually list complex representations, so it is useful to have l(G,Y) in terms of a decomposition of C^Y.

Write C^Y as a direct sum of irreducible subrepresentations V_i, with i in an index set I. The character of a representation V, written phi with index V, sends g to the trace of g on V. A representation is of real type if some basis makes all its matrices real, of complex type if its character takes a value that is not real, and of quaternionic type if its character is real but it is not of real type.

For the quaternion group with eight elements acting on itself by multiplication, C^Y contains four representations of dimension one, all of real type, and two copies of a representation of dimension two, which is of quaternionic type. The formula below gives 4 + 2/2 = 5 real summands.

**Theorem 1.1 (Multiplicities for a transitive action).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Finite}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)](y:Y)(I:\operatorname{Type})[\operatorname{DecidableEq}\left(I\right)](V:I\to \operatorname{Sub}_{G}(\mathbb{C}^{Y}))\\&\quad (E:\operatorname{Type})[\operatorname{AddCommGroup}\left(E\right)][\operatorname{Module}\left(\mathbb{C}, E\right)](\rho:\operatorname{Rep}\left(G, E\right)),\\&\quad (G\text{ acts transitively on }Y)\land \mathbb{C}^{Y}\text{ is the direct sum of the }V_{i} \land(\forall i \in I,\;V_{i}\text{ is irreducible })\land \rho \text{ is irreducible } \Rightarrow\\&\quad \lvert\{i \in I \mid \varphi_{V_{i}}=\varphi_{\rho}\}\rvert=\operatorname{dim}\{v \in E \mid \forall g \in G,\;g\cdot y=y \Rightarrow \rho(g)v=v\}\\&\quad \land((\forall g \in G,\;g\cdot y=y \Rightarrow g=1)\Rightarrow \lvert\{i \in I \mid \varphi_{V_{i}}=\varphi_{\rho}\}\rvert=\operatorname{dim}\left(E\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes.ncard_character_eq_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Frobenius reciprocity for the trivial representation of a point stabiliser. Suppose first that G is finite. The character of C^Y counts fixed points. Its inner product with the character of rho is a sum over the points of Y, and by transitivity every point contributes the same average of the character over its stabiliser. That average is the dimension of the space of fixed vectors.

In general G acts on the finite set Y through a finite group of permutations. If the elements of G that fix every point act trivially on E, then rho is a representation of this finite group. Otherwise both sides are zero. The vectors fixed by all these elements form a subrepresentation different from E, so only the zero vector is fixed by them, and the same holds for the larger stabiliser of y.

In this case no V_i has the character of rho either. Suppose that V_i had this character and that k fixes every point. Then E is finite-dimensional, and rho(g k) and rho(g) have the same trace for every g, because k acts trivially on V_i. The maps rho(g) span all linear maps of E by the density theorem of Jacobson, so rho(k) is the identity. This holds for every such k, against the assumption.

In a regular action only the identity fixes a point. All vectors of E are then fixed, and rho occurs as often as its dimension.

Transitivity is needed. When the trivial group acts on two points, the trivial representation occurs twice, and its space of fixed vectors has dimension one. This example was checked by hand and is not compiled in Lean.

**Theorem 1.2 (The number of real summands from the types).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{Fintype}\left(Y\right)][\operatorname{MulAction}\left(G, Y\right)],\\&\quad (\exists n \in \mathbb{N},\;\exists V:\operatorname{Fin}\left(n\right)\to \operatorname{Sub}_{G}(\mathbb{C}^{Y}),\;\mathbb{C}^{Y}\text{ is the direct sum of the }V_{i} \land(\forall i \in \operatorname{Fin}\left(n\right),\;V_{i}\text{ is irreducible }))\\&\quad \land(\forall(I:\operatorname{Type})[\operatorname{DecidableEq}\left(I\right)](V:I\to \operatorname{Sub}_{G}(\mathbb{C}^{Y})),\;\mathbb{C}^{Y}\text{ is the direct sum of the }V_{i} \land(\forall i \in I,\;V_{i}\text{ is irreducible })\Rightarrow\\&\quad \quad 2\cdot \ell(G,Y)=2\cdot \lvert\{i \in I \mid \operatorname{IsRealType}\left(V_{i}\right)\}\rvert\\&\quad \quad \quad +\lvert\{i \in I \mid \operatorname{IsComplexType}\left(V_{i}\right)\}\rvert+\lvert\{i \in I \mid \operatorname{IsQuaternionicType}\left(V_{i}\right)\}\rvert\\&\quad \quad \land(\forall \varphi:G\to \mathbb{C},\;\lvert\{i \in I \mid \varphi_{V_{i}}=\overline{\varphi}\}\rvert=\lvert\{i \in I \mid \varphi_{V_{i}}=\varphi\}\rvert)\\&\quad \quad \land(\forall j \in I,\;\operatorname{IsQuaternionicType}\left(V_{j}\right) \Rightarrow \lvert\{i \in I \mid \varphi_{V_{i}}=\varphi_{V_{j}}\}\rvert \text{ is even }))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes.irrLength_eq_types` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m be the multiplicity of an irreducible character. The theorem says that l(G,Y) is the sum of m over the characters of real type, plus the sum of m over the conjugate pairs of characters of complex type, plus the sum of m/2 over the characters of quaternionic type. The last two conditions make sure that conjugate characters can be paired and that m/2 is an integer.

Each irreducible real summand contributes one summand of real type to C^Y, or two conjugate summands that are not of real type. How many irreducible summands have a given character or type does not depend on the decomposition, so the count for one decomposition holds for all.

For finite groups the three types and their relation to irreducible real representations are classical. A textbook account is Section 13.2 of J.-P. Serre, Linear Representations of Finite Groups. The formula is an application of that theory to a permutation representation.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes.irrLength_eq_types`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes.ncard_character_eq_finrank`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification](Complexification.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength](IrreducibleLength.md)
