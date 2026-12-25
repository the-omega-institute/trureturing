# Relabelling symmetry and uniform dephasing

## Abstract

Covariant dephasing has one real parameter per orbital and is uniform exactly for 2-transitive relabellings.

Let G be a group of permutations of N labels, and let U(g) be the permutation matrix that sends the basis vector at x to the basis vector at g(x). The set D(G) consists of the completely positive linear maps Φ on complex N by N matrices that fix every basis projector |x⟩⟨x| and satisfy Φ(U(g) ρ U(g)*) = U(g) Φ(ρ) U(g)* for every g in G and every matrix ρ. Trace preservation follows from these conditions. An orbital is an orbit of G on ordered pairs of distinct labels.

**Theorem 1.1 (Uniform dephasing characterizes 2-transitivity).**

$$\begin{aligned}(\mathcal{D}\left(G\right) \subseteq \{\rho \mapsto c\rho+(1-c)\operatorname{diag}\left(\rho\right) \mid c\in \mathbb{R}\} \iff \operatorname{TwoTransitive}\left(G\right)) \land\\(\mathcal{D}\left(G\right)=\{\rho \mapsto c\rho+(1-c)\operatorname{diag}\left(\rho\right) \mid c\in \mathbb{R}, -\frac{1}{N-1} \le c \le 1\}\\\iff \operatorname{TwoTransitive}\left(G\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing.covariantDephasing_eq_uniform_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix diag(ρ) keeps the diagonal of ρ and has zeros elsewhere. The group G is 2-transitive when some element of G carries any ordered pair of distinct labels to any other. Already the inclusion in the uniform family forces 2-transitivity.

The statement has no lower bound on N. For N ≤ 1 there is no ordered pair of distinct labels, so every G is 2-transitive, D(G) consists of the identity map alone, and every c gives that map. The parameter interval is then [0,1] for N = 1, where the quotient by zero is read as zero, and the single point 1 for N = 0. The interval has its usual meaning for N ≥ 2.

The Choi matrix of Φ is positive semidefinite. Fixing the basis projectors makes its diagonal entry at (a,b) vanish for a ≠ b, so the whole row and column vanish. Hence Φ multiplies each entry of ρ by the matching entry of a positive semidefinite matrix C with unit diagonal. Covariance says that C is constant on orbitals.

Any real function f on orbitals gives a Hermitian zero-diagonal matrix H(f) whose entry at (x,y) has real plus imaginary part f(x,y), and every invariant Hermitian zero-diagonal matrix arises once in this way. If G is 2-transitive, f is a constant c. Testing 1 + H(f) on the all-ones vector and on a difference of two basis vectors gives the two bounds on c. Conversely, 1 + H(f) is a nonnegative combination of the all-ones matrix J and (N·1 − J)*(N·1 − J). If G is not 2-transitive, take f to be the indicator of one orbital. For a small positive t the matrix 1 + tH(f) is positive semidefinite and lies outside the uniform family.

The ingredients are known. Completely positive maps that preserve diagonal entries were characterized by Li and Woerdeman (Linear Algebra Appl. 255, 1997, 247–258); a unital channel that fixes the diagonal matrices is entrywise multiplication by a correlation matrix (stated with that reference as Proposition 24 of arXiv:2306.04077v1). The uniform family with the range −1/(N−1) ≤ c ≤ 1 is the phase-damping channel of King (arXiv:quant-ph/0204172v2, Definition 4). Matrices invariant under a permutation group form its centralizer algebra, spanned by the 0-1 matrices of the orbits on ordered pairs (Higman's coherent configurations, see arXiv:2208.04049v1, Section 2). The two statements here combine these facts. No source for the combined statements was found in the searches made, and no novelty is claimed.

**Theorem 1.2 (One real parameter per orbital).**

$$\operatorname{affdim}\left(\mathcal{D}\left(G\right)\right)=\operatorname{card}\left(\operatorname{Orbitals}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing.finrank_vectorSpan_covariantDephasing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real affine dimension of D(G) is the dimension of the real span of differences of its members. The real encoding identifies that span with a subspace of the real functions on orbitals. Every direction f occurs because 1 + tH(f) is positive semidefinite for a small positive t, so the subspace is the whole space. A pair of distinct orbitals exchanged by transposition contributes two parameters, the real and imaginary parts of one complex entry.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing.covariantDephasing_eq_uniform_iff`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing.finrank_vectorSpan_covariantDephasing`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
