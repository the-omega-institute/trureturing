# Local socles and finite quotient witnesses

## Abstract

For split residue fields, separate surjectivity onto the local socle duals characterizes minimality. The same socle tests classify all competing ideals for a finite witness.

For a finite scheme over a field K, an invertible section module is free of rank one on each local factor. Choose local generators to identify the section module with the regular module of the product. A closed subscheme given by an ideal I then has section module the quotient by I. Changing the generators acts by multiplication by units and preserves the supported socle subspaces.

**Definition 1.1 (Socle supported at a single factor).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{LocalAlgebraFamilies}\left(K, idx\right),\; \forall i \in idx,\; \forall y \in \operatorname{DependentProduct}\left(A\right),\; y \in \operatorname{factorSocle}\left(A, i\right) \Leftrightarrow \left(\exists x \in \operatorname{A}\left(i\right),\; \operatorname{single}\left(i, x\right) = y \land \left(\forall a \in \operatorname{A}\left(i\right),\; a \in \operatorname{maximalIdeal}\left(\operatorname{A}\left(i\right)\right) \Rightarrow a \cdot x = 0\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/FiniteWitnessSocle.factorSocle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The single-coordinate map inserts a vector at index i and is zero in every other factor. The supported socle is the image under this map of the subspace defined by the displayed annihilation condition. Locality is a typeclass hypothesis. The definition applies without a finiteness assumption.

**Theorem 1.2 (Minimality detected by restriction to each local socle).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{FiniteDimensionalLocalAlgebraFamilies}\left(K, idx\right),\; \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{algebraMap}\left(K, \operatorname{ResidueField}\left(\operatorname{A}\left(i\right)\right)\right)\right)\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, \operatorname{DependentProduct}\left(A\right)\right)\right),\; \left(\forall I \in \operatorname{Ideal}\left(\operatorname{DependentProduct}\left(A\right)\right),\; E \leq \operatorname{dualAnnihilator}\left(\operatorname{restrictScalars}\left(K, I\right)\right) \Rightarrow I = bot\right) \Leftrightarrow \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{dualRestrict}\left(E, \operatorname{factorSocle}\left(A, i\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index type is arbitrary. The factors are finite-dimensional and have residue field K via their structure maps. Each supported socle is finite-dimensional as the image of a subspace of its factor. A nonzero ideal has nonzero projection to some local factor. Its last nonzero product with a power of the maximal ideal supplies a nonzero socle vector. Multiplication by the idempotent of that factor places this vector in the original ideal. Conversely, a nonzero common-kernel vector in a supported socle generates a nonzero ideal contained in the common kernel because the residue action is scalar. Dualizing the evaluation pairing gives the test by surjectivity. It is a separate test at every factor. A functional nonzero at both reduced factors gives a minimal line for two reduced points. This line has dimension one and the sum of the two socle duals has dimension two.

**Definition 1.3 (Vector span of a quotient).**

$$\forall K \in Fields,\; \forall B \in \operatorname{CommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \forall I \in \operatorname{Ideal}\left(B\right),\; \operatorname{quotientSpan}\left(s, I\right) = \operatorname{dualAnnihilator}\left(\operatorname{comap}\left(s, \operatorname{restrictScalars}\left(K, I\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

B is the common section algebra after trivializing the invertible sheaf. V is the vector space of ambient linear forms. The map s restricts these forms to B. The annihilator of the inverse image of I is the vector span in the ambient dual. Equivalently, it is the image of the dual of restriction to B modulo I.

**Theorem 1.4 (Span of the scheme intersection).**

$$\forall K \in Fields,\; \forall B \in \operatorname{CommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall I \in \operatorname{Ideal}\left(B\right),\; \forall J \in \operatorname{Ideal}\left(B\right),\; \operatorname{quotientSpan}\left(s, \operatorname{sup}\left(I, J\right)\right) = \operatorname{inf}\left(\operatorname{quotientSpan}\left(s, I\right), \operatorname{quotientSpan}\left(s, J\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan_sup_eq_inf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite embedded schemes, the sum of their ideals in the common union cuts out their scheme intersection. For the surjective restriction map, the additive subgroup preimage-of-sum law makes inverse image preserve this sum. Taking annihilators gives the displayed intersection law. In the projective application, separation through length 2r supplies the surjection for a union of two witnesses of length at most r. This is the algebraic form of Buczyński–Jelisiejew, Lemma 4.7(ii)–(iii), arXiv:1703.02770.

**Theorem 1.5 (Ideals of competitors that carry the plane).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{LocalAlgebraFamilies}\left(K, idx\right),\; \forall B \in \operatorname{FiniteDimensionalCommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall q \in \operatorname{AlgebraMaps}\left(K, B, \operatorname{DependentProduct}\left(A\right)\right),\; \operatorname{Surjective}\left(q\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, \operatorname{DependentProduct}\left(A\right)\right)\right),\; \forall J \in \operatorname{Ideal}\left(B\right),\; \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{dualRestrict}\left(E, \operatorname{factorSocle}\left(A, i\right)\right)\right)\right) \Rightarrow \left(\operatorname{map}\left(\operatorname{dualMap}\left(\operatorname{comp}\left(\operatorname{toLinearMap}\left(q\right), s\right)\right), E\right) \leq \operatorname{quotientSpan}\left(s, J\right) \Leftrightarrow J \leq \operatorname{ker}\left(q\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_span_iff_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first witness is the kernel quotient of the surjective K-algebra map q. The index type is arbitrary. Each factor is finite-dimensional because its coordinate projection composed with q is a surjective linear map from the finite-dimensional algebra B. Transport E to the ambient dual by the dual of the underlying linear map of q composed with s. If a competitor carries this plane, the span-intersection law places the plane in the span of the quotient by the sum of the ideals. The sufficient socle criterion forces the image of that sum under q to vanish. Conversely, an ideal contained in the kernel has a quotient span containing the kernel quotient span, so it carries the plane. Thus the first witness is contained as an embedded subscheme in every competitor carrying the plane, with no bound on the dimension of its quotient in B.

**Theorem 1.6 (Equality with the witness ideal).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{LocalAlgebraFamilies}\left(K, idx\right),\; \forall B \in \operatorname{FiniteDimensionalCommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall q \in \operatorname{AlgebraMaps}\left(K, B, \operatorname{DependentProduct}\left(A\right)\right),\; \operatorname{Surjective}\left(q\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, \operatorname{DependentProduct}\left(A\right)\right)\right),\; \forall J \in \operatorname{Ideal}\left(B\right),\; \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{dualRestrict}\left(E, \operatorname{factorSocle}\left(A, i\right)\right)\right)\right) \Rightarrow \left(J = \operatorname{ker}\left(q\right) \Leftrightarrow \left(\operatorname{map}\left(\operatorname{dualMap}\left(\operatorname{comp}\left(\operatorname{toLinearMap}\left(q\right), s\right)\right), E\right) \leq \operatorname{quotientSpan}\left(s, J\right) \land \operatorname{finrank}\left(K, \operatorname{Quotient}\left(B, J\right)\right) \leq \operatorname{finrank}\left(K, \operatorname{Quotient}\left(B, \operatorname{ker}\left(q\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The containment criterion gives inclusion of the competitor ideal in the kernel of q. Comparing quotient dimensions then forces equality of the two ideals because B is finite-dimensional. Equality in turn gives both plane inclusion and the dimension bound. For B equal to the product of two copies of K and q the first projection, take s to be the identity, E the full dual of K and J the zero ideal. The plane inclusion holds and the competitor quotient has dimension two while the witness quotient has dimension one. In the projective application, B is the algebra of the common finite union and s is restriction after trivializing the section module. The component correspondence in Conjecture 9 of Buczyńska, Buczyński and Gałązka, arXiv:2507.21586v2, still requires the Hilbert scheme of points, the universal finite flat family and its twisted section bundle with base change, the relative Grassmann incidence, and its proper projection with closed images. The open local socle bound and the nonempty open set of minimal planes must be connected to this incidence, with low-socle exhaustion, padding and the choice of a witness outside the other Hilbert components to compare maximal images. The sufficiently ample embedding hypothesis and the Veronese separation bound still need formal statements.

## References

- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.factorSocle`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_span_iff_le`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_unique`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_iff`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan_sup_eq_inf`
