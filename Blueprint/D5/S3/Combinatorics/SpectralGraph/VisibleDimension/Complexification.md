# Complexification of Irreducible Real Summands

## Abstract

An irreducible real summand of a permutation representation stays irreducible over the complex numbers, or it splits into an irreducible representation and its complex conjugate.

Let a group G act on a set Y. It acts on real and on complex functions on Y by moving the points. A linear subspace that G maps to itself is a subrepresentation, and it is irreducible if it is nonzero and contains no other subrepresentation except zero. The sets of subrepresentations are written Sub_G(R^Y) and Sub_G(C^Y).

A space that is irreducible over the real numbers can split when complex numbers are allowed. The rotations of a triangle act irreducibly on the real plane of vectors (a, b, c) with a + b + c = 0. Over the complex numbers this plane is the sum of the lines through (1, w, w^2) and (1, w^2, w), where w is a primitive cube root of unity. These two lines are complex conjugates of each other.

Frobenius and Schur sorted irreducible complex representations into three types. The type depends on whether some basis makes all matrices real, and on whether the character, which is the trace of the matrices, is real. A representation of G on a complex vector space W is a homomorphism rho from G to the group of invertible linear maps of W, and Rep(G,W) is the set of these homomorphisms.

**Definition 1.1 (Representations of real type).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](W:\operatorname{Type})[\operatorname{AddCommGroup}\left(W\right)][\operatorname{Module}\left(\mathbb{C}, W\right)](\rho:\operatorname{Rep}\left(G, W\right)),\;\operatorname{IsRealType}\left(\rho\right) \Leftrightarrow\\&\quad \exists n \in \mathbb{N},\;\exists b \in \operatorname{Basis}\left(\operatorname{Fin}\left(n\right), W\right),\;\forall g \in G,\;\forall i,j \in \operatorname{Fin}\left(n\right),\;\operatorname{coeff}_{b,i}(\rho(g)b_{j})\in \mathbb{R}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsRealType` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Basis(Fin(n),W) is the set of bases of W with n members, and coeff with indices b and i is the coefficient of the basis vector b_i. A representation of real type is finite-dimensional.

**Definition 1.2 (Representations of complex type).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](W:\operatorname{Type})[\operatorname{AddCommGroup}\left(W\right)][\operatorname{Module}\left(\mathbb{C}, W\right)](\rho:\operatorname{Rep}\left(G, W\right)),\;\operatorname{IsComplexType}\left(\rho\right) \Leftrightarrow \exists g \in G,\;\neg(\operatorname{tr}\left(\rho(g)\right) \in \mathbb{R})\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsComplexType` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The function that sends g to the trace of rho(g) is the character of rho.

**Definition 1.3 (Representations of quaternionic type).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](W:\operatorname{Type})[\operatorname{AddCommGroup}\left(W\right)][\operatorname{Module}\left(\mathbb{C}, W\right)](\rho:\operatorname{Rep}\left(G, W\right)),\;\operatorname{IsQuaternionicType}\left(\rho\right) \Leftrightarrow(\forall g \in G,\;\operatorname{tr}\left(\rho(g)\right) \in \mathbb{R})\land \neg \operatorname{IsRealType}\left(\rho\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsQuaternionicType` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The smallest example is the two-dimensional representation of the quaternion group with eight elements. Its character has the values 2, -2 and 0, but no basis makes all its matrices real. This example was checked by hand and is not compiled in Lean.

**Definition 1.4 (The complex permutation representation).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)](g:G)(f:\mathbb{C}^{Y})(y:Y),\;(\pi(g)f)(y)=f(g^{-1}\cdot y)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.permRepC` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formula is the same as for real functions.

**Definition 1.5 (Real part of a function).**

$$\begin{aligned}&\forall(Y:\operatorname{Type})(f:\mathbb{C}^{Y})(y:Y),\;(\Re f)(y)=\Re(f(y))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.reMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map from C^Y to R^Y is linear over the real numbers and commutes with the action of G.

**Definition 1.6 (Imaginary part of a function).**

$$\begin{aligned}&\forall(Y:\operatorname{Type})(f:\mathbb{C}^{Y})(y:Y),\;(\operatorname{Im}f)(y)=\operatorname{Im}\left(f(y)\right)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.imMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This map is also linear over the real numbers and commutes with the action of G.

**Definition 1.7 (Real functions as complex functions).**

$$\begin{aligned}&\forall(Y:\operatorname{Type})(f:\mathbb{R}^{Y})(y:Y),\;(\iota f)(y)=f(y)\in \mathbb{C}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.ofR` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map iota embeds R^Y in C^Y.

**Definition 1.8 (The conjugate subrepresentation).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)](T:\operatorname{Sub}_{G}(\mathbb{C}^{Y})),\;\overline{T}=\{f \in \mathbb{C}^{Y} \mid \overline{f} \in T\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.conjRep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bar over a function denotes complex conjugation of its values. G only moves points, so it maps the conjugate subspace to itself.

**Definition 1.9 (The complexification of a real subrepresentation).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)][\operatorname{Fintype}\left(Y\right)](U:\operatorname{Sub}_{G}(\mathbb{R}^{Y})),\\&\quad U_{\mathbb{C}}=\{f \in \mathbb{C}^{Y} \mid \Re f \in U \land \operatorname{Im}f \in U\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.complexify` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

These are the functions p + i q with p and q in U. The complex dimension of U_C equals the real dimension of U.

**Theorem 1.10 (An irreducible summand stays irreducible or splits into two conjugates).**

$$\begin{aligned}&\forall(G:\operatorname{Type})[\operatorname{Group}\left(G\right)](Y:\operatorname{Type})[\operatorname{MulAction}\left(G, Y\right)][\operatorname{Fintype}\left(Y\right)](U:\operatorname{Sub}_{G}(\mathbb{R}^{Y})),\\&\quad \operatorname{IsRealType}\left(U_{\mathbb{C}}\right) \land(U\text{ is irreducible } \Leftrightarrow U_{\mathbb{C}}\text{ is irreducible }\\&\quad \quad \lor(\exists T \in \operatorname{Sub}_{G}(\mathbb{C}^{Y}),\;T\text{ is irreducible } \land \neg \operatorname{IsRealType}\left(T\right)\\&\quad \quad \quad \land(\forall f \in T,\;f \in \overline{T} \Rightarrow f=0)\land T+\overline{T}=U_{\mathbb{C}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.isIrreducible_iff_complexify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A basis of U over the real numbers is a basis of U_C over the complex numbers, and in this basis G acts on U_C by real matrices. So U_C is of real type for every U, irreducible or not.

Suppose that U is irreducible and that U_C contains an irreducible subrepresentation T different from U_C. The sum of T and its conjugate and their intersection are both closed under conjugation, so they come from real subrepresentations of U, and irreducibility of U leaves only zero and U. Hence the intersection is zero and the sum is U_C. If T were of real type, a real form of T would give a proper nonzero subrepresentation of U.

In the other direction, a nonzero subrepresentation P of U with P different from U has a complexification between zero and U_C. This is impossible if U_C is irreducible. In the second case P_C would be a complement of the conjugate of T in U_C and therefore isomorphic to T. But P_C is of real type and T is not.

In the second case it matters that T is not of real type. For the trivial group acting on two points, U = R^Y is not irreducible, but C^Y is the sum of the line through (1, i) and its conjugate. This example was checked by hand and is not compiled in Lean.

The pieces T and its conjugate can be isomorphic. This happens for the quaternion group with eight elements acting on itself by multiplication, where a real summand of dimension four splits into two copies of the two-dimensional representation. This example was checked by hand and is not compiled in Lean.

For finite groups this dichotomy is classical. A textbook account of the three types and of real representations is Section 13.2 of J.-P. Serre, Linear Representations of Finite Groups. Here G may be infinite.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsComplexType`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsQuaternionicType`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.IsRealType`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.complexify`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.conjRep`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.imMap`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.isIrreducible_iff_complexify`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.ofR`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.permRepC`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification.reMap`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength](IrreducibleLength.md)
