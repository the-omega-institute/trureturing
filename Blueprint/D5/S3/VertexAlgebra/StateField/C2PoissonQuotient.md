# The actual C2 Poisson quotient

## Abstract

The actual C2 Poisson quotient

Let F be an arbitrary complex StateFieldVertexAlgebra. Its state-field map, vacuum, translation T, creation, lower truncation, locality and finite-support integer Borcherds identity determine the construction. Write a_(n)b for the coefficient of z^(-n-1) in Y(a,z)b. Define C2 to be the complex linear span of a_(-2)b for all states a and b. The definition imposes no positivity, homogeneity or pre-existing ideal condition.

Creation at mode minus two gives T(a)=a_(-2)vacuum. The iterate against the vacuum gives (Ta)_(n)b=-n a_(n-1)b for negative n. Induction and characteristic zero put every product a_(n)b with n at most minus two in C2. These statements concern the literal span, rather than a closure supplied as a premise.

Borcherds at (p,q,r)=(-1,-2,0) expresses a_(-1)(u_(-2)v) as u_(-2)(a_(-1)v) plus a finite sum whose outside modes are at most minus three. Thus mode minus one preserves C2 in its second argument. The ordinary zero mode is a derivation of every mode product, so it preserves C2 generators and their span. Skew symmetry modulo translations gives a_(-1)b=b_(-1)a and a_(0)b=-b_(0)a in the quotient, supplying stability in the first argument too.

The iterate at (0,-1,-1) has leading term a_(-1)(b_(-1)c). Every remaining term has an outside mode at most minus two, so the quotient normal product is associative. The vacuum is its unit. The quotient is therefore a Mathlib CommRing and a complex Algebra. The zero-mode product is complex bilinear, alternating and satisfies Jacobi, giving Mathlib LieRing and LieAlgebra instances. Borcherds at (0,-1,0) proves the Leibniz identity for these same multiplication and bracket operations. Together these are the C2 Poisson algebra, without a pre-assumed Poisson structure.

Let P be the existing PositiveSector: it is closed under T and modes zero and minus one, and the vacuum line together with P spans V. Translation of every state is positive. The identity (Ta)_(-1)b=a_(-2)b and the vacuum-plus-positive decomposition of b prove C2 contained in C1. Let m be the image of P in V/C2. Multiplication by an arbitrary quotient class preserves m, since its representative is a scalar vacuum plus a positive state. The complex span of xy for x,y in m is exactly the ordinary ideal square m squared. Leibniz proves that this square is a Lie ideal in m.

The image of ambient C1 in V/C2 is precisely that product span: translations map to zero and positive normal products map to products of positive classes. Since C2 is contained in C1, the composite P to m to m/m squared has kernel C1. It is surjective, so the first isomorphism theorem gives P/C1 isomorphic to m/m squared. The representative zero-mode formulas show that the isomorphism is a Lie isomorphism for the existing positive C1 construction and the first-order Poisson bracket.

For the geometric interpretation at the vacuum point, supply a linear vacuum coefficient with value one on the vacuum and value zero on P. This is an independent splitting hypothesis; spanning alone does not supply it. Its multiplicativity follows by splitting both inputs and using positive normal-product closure. It kills C2 and descends to an algebra augmentation V/C2 to the complex numbers, whose kernel is exactly m. Every Poisson bracket has augmentation zero. Thus the Lie equivalence identifies the positive C1 quotient with the Poisson cotangent Lie algebra at this augmentation point. No C2 cofiniteness, dimension statement, conformal grading, VOA existence or analytic hypothesis is inferred.

**Definition 1.1 (The literal C2 span).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c2`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c2` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complex span of a_(-2)b over arbitrary pairs of ambient states.

**Definition 1.2 (The C2 quotient module).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Quotient`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Quotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The state space modulo the literal C2 span.

**Theorem 1.3 (Stability in both arguments).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.mode_stability`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.mode_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If b lies in C2, then a_(-1)b, b_(-1)a, a_(0)b and b_(0)a all lie in C2, for every ambient state a.

**Definition 1.4 (The descended normal product).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bilinear multiplication on V/C2 obtained from mode minus one.

**Definition 1.5 (The descended zero-mode bracket).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracketMap`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracketMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bilinear bracket on V/C2 obtained from the ordinary mode zero.

**Theorem 1.6 (Normal products on representatives).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct_mk`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct_mk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The descended product of class(a) and class(b) is class(a_(-1)b).

**Theorem 1.7 (Brackets on representatives).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracket_mk`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracket_mk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The descended bracket of class(a) and class(b) is class(a_(0)b).

**Definition 1.8 (The commutative ring).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientRing`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientRing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual quotient normal product is unital, commutative and associative, with its existing quotient additive group.

**Definition 1.9 (The complex algebra).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientAlgebra`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientAlgebra` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inherited complex scalar multiplication is compatible with the quotient ring product.

**Definition 1.10 (The quotient Lie ring).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieRingQuotient`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieRingQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual quotient zero-mode bracket is alternating and satisfies the Jacobi identity.

**Definition 1.11 (The complex Lie algebra).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieAlgebraComplexQuotient`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieAlgebraComplexQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero-mode Lie bracket is compatible with the inherited complex scalar multiplication.

**Definition 1.12 (The positive image Lie algebra).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveImage`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveImage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image of the positive sector in the actual C2 quotient, closed under the zero-mode bracket.

**Definition 1.13 (The positive image ring ideal).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveIdeal`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveIdeal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiplication by every quotient element preserves the positive image.

**Definition 1.14 (Products of positive classes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complex span of products xy with both x and y in the positive image.

**Theorem 1.15 (The ordinary ideal square).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan_eq_ideal_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan_eq_ideal_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product span is exactly the restriction to complex scalars of the ordinary ring ideal square of the positive image.

**Definition 1.16 (The square as a Lie ideal).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareLieIdeal`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareLieIdeal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive-image bracket preserves its product square by Leibniz.

**Definition 1.17 (First-order Poisson classes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Cotangent`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Cotangent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive image modulo its ordinary ideal square, carrying the induced Lie algebra structure.

**Definition 1.18 (The natural C1 cotangent Lie equivalence).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c1CotangentEquiv`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c1CotangentEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The existing positive C1 Lie quotient is naturally isomorphic to the positive image modulo its square. The map sends the C1 class of a to the cotangent class of its C2 class.

**Definition 1.19 (The independent vacuum splitting).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.VacuumCoefficient`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.VacuumCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A complex linear functional taking the vacuum to one and vanishing on the positive sector.

**Definition 1.20 (The derived algebra augmentation).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation`

*Formalization.* `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vacuum coefficient descends to a complex algebra map from V/C2 to the complex numbers; multiplicativity is proved from the actual modes.

**Theorem 1.21 (The augmentation kernel).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A quotient class has vacuum coefficient zero if and only if it lies in the positive image.

**Theorem 1.22 (The augmentation is Poisson).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_bracket`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_bracket` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The augmentation sends every Poisson bracket to zero, so all Hamiltonian derivations vanish at the vacuum augmentation point.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Cotangent`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.Quotient`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.VacuumCoefficient`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_bracket`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.augmentation_kernel`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracketMap`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.bracket_mk`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c1CotangentEquiv`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.c2`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieAlgebraComplexQuotient`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.instLieRingQuotient`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.mode_stability`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.normalProduct_mk`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveIdeal`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.positiveImage`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientAlgebra`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.quotientRing`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareLieIdeal`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.squareSpan_eq_ideal_square`
- Dependency: [D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient](PositiveIndecomposableLieQuotient.md)
