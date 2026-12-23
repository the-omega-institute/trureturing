# Local socles and finite quotient witnesses

## Abstract

The absence of a nonzero ideal annihilated by a plane is equivalent to uniform classification of competing quotient ideals. Local socle restrictions give a sufficient test and characterize minimality over split residue fields.

For a finite scheme over a field K, an invertible section module is free of rank one on each local factor. Choose local generators to identify the section module with the regular module of the product. A closed subscheme given by an ideal I then has section module the quotient by I. Changing the generators acts by multiplication by units and preserves the supported socle subspaces.

**Definition 1.1 (Socle supported at a single factor).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{LocalAlgebraFamilies}\left(K, idx\right),\; \forall i \in idx,\; \forall y \in \operatorname{DependentProduct}\left(A\right),\; y \in \operatorname{factorSocle}\left(A, i\right) \Leftrightarrow \left(\exists x \in \operatorname{A}\left(i\right),\; \operatorname{single}\left(i, x\right) = y \land \left(\forall a \in \operatorname{A}\left(i\right),\; a \in \operatorname{maximalIdeal}\left(\operatorname{A}\left(i\right)\right) \Rightarrow a \cdot x = 0\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/FiniteWitnessSocle.factorSocle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The single-coordinate map inserts a vector at index i and is zero in every other factor. The supported socle is the image under this map of the subspace defined by the displayed annihilation condition. Locality is a typeclass hypothesis. The definition applies without a finiteness assumption.

**Theorem 1.2 (Socle restrictions imply minimality).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{FiniteDimensionalLocalAlgebraFamilies}\left(K, idx\right),\; \forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, \operatorname{DependentProduct}\left(A\right)\right)\right),\; \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{dualRestrict}\left(E, \operatorname{factorSocle}\left(A, i\right)\right)\right)\right) \Rightarrow \left(\forall L \in \operatorname{Ideal}\left(\operatorname{DependentProduct}\left(A\right)\right),\; E \leq \operatorname{dualAnnihilator}\left(\operatorname{restrictScalars}\left(K, L\right)\right) \Rightarrow L = bot\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_of_socle_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero ideal has nonzero projection to some local factor. Its last nonzero product with a power of the maximal ideal supplies a nonzero socle vector. The idempotent of that factor places the vector in the original ideal. The supported socle is finite-dimensional, so surjectivity onto its dual yields a functional in E that detects this vector.

**Theorem 1.3 (Minimality detected by restriction to each local socle).**

$$\forall K \in Fields,\; \forall idx \in Type,\; \forall A \in \operatorname{FiniteDimensionalLocalAlgebraFamilies}\left(K, idx\right),\; \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{algebraMap}\left(K, \operatorname{ResidueField}\left(\operatorname{A}\left(i\right)\right)\right)\right)\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, \operatorname{DependentProduct}\left(A\right)\right)\right),\; \left(\forall L \in \operatorname{Ideal}\left(\operatorname{DependentProduct}\left(A\right)\right),\; E \leq \operatorname{dualAnnihilator}\left(\operatorname{restrictScalars}\left(K, L\right)\right) \Rightarrow L = bot\right) \Leftrightarrow \left(\forall i \in idx,\; \operatorname{Surjective}\left(\operatorname{dualRestrict}\left(E, \operatorname{factorSocle}\left(A, i\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index type is arbitrary. Each residue field is K via its structure map. In that case a nonzero common-kernel vector in a supported socle generates a nonzero ideal contained in the common kernel because the residue action is scalar. Dualizing the evaluation pairing gives the test by surjectivity. A functional nonzero at both reduced factors gives a minimal line for two reduced points. This line has dimension one and the sum of the two socle duals has dimension two.

**Definition 1.4 (Vector span of a quotient).**

$$\forall K \in Fields,\; \forall B \in \operatorname{CommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \forall I \in \operatorname{Ideal}\left(B\right),\; \operatorname{quotientSpan}\left(s, I\right) = \operatorname{dualAnnihilator}\left(\operatorname{comap}\left(s, \operatorname{restrictScalars}\left(K, I\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite union, B is its algebra and V is the space of ambient linear forms. The map s restricts the forms to B after trivializing the invertible sheaf. The annihilator of the inverse image of I is the vector span in the ambient dual. Equivalently, it is the image of the dual of restriction to B modulo I.

**Theorem 1.5 (Span of the scheme intersection).**

$$\forall K \in Fields,\; \forall B \in \operatorname{CommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall I \in \operatorname{Ideal}\left(B\right),\; \forall J \in \operatorname{Ideal}\left(B\right),\; \operatorname{quotientSpan}\left(s, \operatorname{sup}\left(I, J\right)\right) = \operatorname{inf}\left(\operatorname{quotientSpan}\left(s, I\right), \operatorname{quotientSpan}\left(s, J\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan_sup_eq_inf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite embedded schemes, the sum of their ideals in the common union cuts out their scheme intersection. For the surjective restriction map, the additive subgroup preimage-of-sum law makes inverse image preserve this sum. Taking annihilators gives the displayed intersection law. In the projective application, separation through length 2r supplies the surjection for a union of two witnesses of length at most r. This is the algebraic form of Buczyński–Jelisiejew, Lemma 4.7(ii)–(iii), arXiv:1703.02770.

**Theorem 1.6 (Uniform containment of competing ideals).**

$$\forall K \in Fields,\; \forall B \in \operatorname{CommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall W \in \operatorname{CommAlgebras}\left(K\right),\; \forall q \in \operatorname{AlgebraMaps}\left(K, B, W\right),\; \operatorname{Surjective}\left(q\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, W\right)\right),\; \left(\forall L \in \operatorname{Ideal}\left(W\right),\; E \leq \operatorname{dualAnnihilator}\left(\operatorname{restrictScalars}\left(K, L\right)\right) \Rightarrow L = bot\right) \Leftrightarrow \left(\forall J \in \operatorname{Ideal}\left(B\right),\; \operatorname{map}\left(\operatorname{dualMap}\left(\operatorname{comp}\left(\operatorname{toLinearMap}\left(q\right), s\right)\right), E\right) \leq \operatorname{quotientSpan}\left(s, J\right) \Leftrightarrow J \leq \operatorname{ker}\left(q\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_span_iff_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be the kernel of q and transport E by the dual of the composite of s with the underlying linear map of q. For each ideal J, the transported plane lies in the quotient span exactly when E annihilates the ideal image of J under q. Surjectivity supplies a preimage in J and then in V. If the competitor carries the plane, the span law places the plane in the span for the ideal sum of I and J. The annihilating-ideal condition forces the image of that sum to vanish, giving J contained in I. Conversely, J contained in I gives span inclusion by reversal under annihilation. To recover the annihilating-ideal condition from the uniform classification, take any ideal L of W annihilated by E and use its preimage under q as J. Its image is L, and the classification gives J contained in I, so L is zero.

**Theorem 1.7 (Uniform equality of competing ideals).**

$$\forall K \in Fields,\; \forall B \in \operatorname{FiniteDimensionalCommAlgebras}\left(K\right),\; \forall V \in \operatorname{VectorSpaces}\left(K\right),\; \forall s \in \operatorname{LinearMaps}\left(K, V, B\right),\; \operatorname{Surjective}\left(s\right) \Rightarrow \left(\forall W \in \operatorname{CommAlgebras}\left(K\right),\; \forall q \in \operatorname{AlgebraMaps}\left(K, B, W\right),\; \operatorname{Surjective}\left(q\right) \Rightarrow \left(\forall E \in \operatorname{Subspaces}\left(K, \operatorname{Dual}\left(K, W\right)\right),\; \left(\forall L \in \operatorname{Ideal}\left(W\right),\; E \leq \operatorname{dualAnnihilator}\left(\operatorname{restrictScalars}\left(K, L\right)\right) \Rightarrow L = bot\right) \Leftrightarrow \left(\forall J \in \operatorname{Ideal}\left(B\right),\; J = \operatorname{ker}\left(q\right) \Leftrightarrow \left(\operatorname{map}\left(\operatorname{dualMap}\left(\operatorname{comp}\left(\operatorname{toLinearMap}\left(q\right), s\right)\right), E\right) \leq \operatorname{quotientSpan}\left(s, J\right) \land \operatorname{finrank}\left(K, \operatorname{Quotient}\left(B, \operatorname{restrictScalars}\left(K, J\right)\right)\right) \leq \operatorname{finrank}\left(K, \operatorname{Quotient}\left(B, \operatorname{restrictScalars}\left(K, \operatorname{ker}\left(q\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Containment and the displayed quotient dimension bound force equality of the ideals in finite-dimensional B. The quotients use the underlying K-submodules of the ideals. For necessity of the annihilating-ideal condition, the preimage of any annihilated ideal L contains the kernel of q, so it automatically meets the required quotient dimension bound. It also carries the plane, and the equality criterion forces the preimage to equal the kernel, making L zero. For B equal to the product of two copies of K and q the first projection, take s to be the identity, E the full dual of K and J the zero ideal. The competitor carries the plane and has quotient dimension two while the witness quotient has dimension one.

For a single local factor that is a proper finite field extension of K, take the line spanned by a nonzero K-linear functional. This line detects every nonzero ideal because the only nonzero ideal is the whole field. The supported socle is the whole factor, whose K-dual has dimension greater than one. The line therefore satisfies the annihilating-ideal condition while failing the socle surjectivity test.

For the projective application, separation through length 2r makes restriction to the union of two witnesses of length at most r surjective. The coordinate maps onto the local factors of the first witness give their finite-dimensionality from B. Apply the sufficient socle theorem to its separate socle restrictions, then apply the uniform classifications. The first witness is contained as an embedded subscheme in each competitor carrying the plane, and the quotient dimension bound gives equality. Over an algebraically closed field the residue maps are surjective, so the standalone socle equivalence also recovers the separate tests from minimality.

The component correspondence in Conjecture 9 of Buczyńska, Buczyński and Gałązka, arXiv:2507.21586v2, still requires the Hilbert scheme of points, the universal finite flat family and its twisted section bundle with base change, the relative Grassmann incidence, and its proper projection with closed images. The open local socle bound and the nonempty open set of minimal planes must be connected to this incidence, with low-socle exhaustion, padding and the choice of a witness outside the other Hilbert components to compare maximal images. The sufficiently ample embedding hypothesis and the Veronese separation bound still need formal statements.

## References

- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.factorSocle`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_span_iff_le`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.finite_witness_unique`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_iff`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.no_proper_quotient_of_socle_surjective`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan`
- Truth anchor: `D5/S3/LinearAlgebra/FiniteWitnessSocle.quotientSpan_sup_eq_inf`
