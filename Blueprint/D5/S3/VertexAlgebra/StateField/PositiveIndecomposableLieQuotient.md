# The Lie algebra of positive strong-generator classes

## Abstract

The Lie algebra of positive strong-generator classes

Let F be a complex StateFieldVertexAlgebra, with its actual state-field map, vacuum, translation T and full finite-support Borcherds identity. Write a_(n)b for the coefficient of z^(-n-1) in Y(a,z)b. The bracket uses the ordinary mode a_(0)b. It does not use the weight-dependent operator a_(wt(a)-1).

A positive sector P is a submodule closed under T, the ordinary zero mode and the normal product a_(-1)b, such that the vacuum line and P span the whole state space. Define C1 as the linear span of T(a), for a in P, and a_(-1)b, for a,b in P. Both generators lie in P. The indecomposable space is P/C1, with the ambient span pulled back along the inclusion of P.

Borcherds at (p,q,r)=(0,n,0) reduces both finite-support sums to their zeroth terms and says that a_(0) is a derivation of every mode product. Translation covariance at n=0 says that a_(0) commutes with T. Consequently a_(0) preserves each C1 generator and its span when a is positive. Skew symmetry says that a_(0)b+b_(0)a is a sum of translation terms. Every translated state is in C1: decompose it into its vacuum and positive parts, and use T(vacuum)=0. This proves stability in the first argument too. Neither C1 stability nor a quotient Lie identity is a premise.

The descended bilinear operation is [class(a),class(b)]=class(a_(0)b). Skew symmetry and characteristic zero give alternation; the n=0 derivation identity gives Jacobi in Leibniz form. Thus these classes carry Mathlib LieRing and complex LieAlgebra instances, which can be inferred by a downstream theorem. If a positive conformal state omega satisfies omega_(0)=T, its class is central.

For the repository Grading interface, take P to be the supremum of all strictly positive integral grades. Assume the vacuum has grade zero, grade zero is contained in the vacuum line, and all grades span the state space. Negative grades are already zero in that interface. Creation and mode grading give T(V_h) contained in V_(h+1), and nonpositive modes preserve the positive span. These facts construct the positive-sector adapter. The image of V_(d+1) in the quotient has shifted degree d, and the bracket of degrees d,e lies in degree d+e. The grading interface supplies mode shifts and spanning; no direct-sum decomposition or independence of the homogeneous images is asserted.

For the conditional c=72 strong-generation program, supply the actual VOA state-field algebra and these grading hypotheses. The result then supplies the Lie algebra on its standard positive C1 classes and the homogeneous zero-mode operation. It proves no existence of such a VOA, strong-generation cutoff, dimension formula, transfer-surjectivity statement, analytic CFT or Monster action.

**Theorem 1.1 (Borcherds gives the zero-mode derivation).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_derivation`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_derivation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer n and all ambient states a,b,c, a_(0)(b_(n)c)=(a_(0)b)_(n)c+b_(n)(a_(0)c).

**Definition 1.2 (The positive-sector adapter).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.PositiveSector`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.PositiveSector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier is a complex submodule; T, mode zero and mode minus one preserve it. Every ambient state is a scalar multiple of the vacuum plus a state in the carrier.

**Definition 1.3 (The ambient standard C1 span).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The span consists of translations of positive states and mode minus one products of two positive states.

**Definition 1.4 (C1 inside the positive sector).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.c1`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.c1` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pull the ambient C1 submodule back along the inclusion of the positive sector.

**Definition 1.5 (Positive indecomposable classes).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.Classes`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.Classes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complex module obtained by quotienting the positive sector by its C1 submodule.

**Theorem 1.6 (C1 lies in the positive sector).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1_le`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation closure and normal-product closure put the entire ambient C1 span in P.

**Theorem 1.7 (Every translated state lies in C1).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_mem_c1`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_mem_c1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every ambient state v, T(v) lies in the standard C1 span, because translation kills its vacuum component.

**Theorem 1.8 (C1 stability in the second argument).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_right`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a belongs to P and b belongs to ambient C1, then a_(0)b belongs to ambient C1.

**Theorem 1.9 (C1 stability in the first argument).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_left`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a belongs to ambient C1 and b belongs to P, then a_(0)b belongs to ambient C1. Skew symmetry reduces this to stability in the second argument.

**Definition 1.10 (The actual product on positive representatives).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveProduct`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bilinear ordinary zero-mode product restricted to P in both inputs and output.

**Definition 1.11 (The bilinear descended bracket).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracketMap`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracketMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual zero-mode product descends in both inputs to P/C1 by the two proved C1 stability properties.

**Theorem 1.12 (The representative formula).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_mk`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_mk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a,b in P, the bracket of their quotient classes is the quotient class of their actual ordinary zero-mode product a_(0)b.

**Definition 1.13 (The quotient Lie ring).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieRingClasses`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieRingClasses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Bilinearity descends from the state-field modes, alternation follows from skew symmetry, and Jacobi follows from Borcherds at (0,0,0).

**Definition 1.14 (The complex Lie algebra).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieAlgebraComplexClasses`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieAlgebraComplexClasses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient Lie bracket is complex bilinear, giving a LieAlgebra instance over the complex numbers.

**Theorem 1.15 (The conformal class is central).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.conformal_class_central`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.conformal_class_central` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any omega in P with ordinary zero-mode operator equal to T and any quotient class x, [class(omega),x]=0.

**Definition 1.16 (The span of positive homogeneous states).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveCarrier`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveCarrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The supremum of grade h over all integers h>0.

**Theorem 1.17 (Translation raises weight by one).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_grade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the vacuum belongs to grade zero and a belongs to grade h, then T(a) belongs to grade h+1, by creation at mode minus two and the grading law.

**Definition 1.18 (Constructing the positive sector from grading).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.sectorOfGrading`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.sectorOfGrading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the vacuum has grade zero, grade zero lies in its span and the grades span V, the strictly positive grades form a PositiveSector for F.

**Definition 1.19 (The shifted homogeneous class subspaces).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.homogeneousClasses`

*Formalization.* `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.homogeneousClasses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an integral degree d, take the image in P/C1 of the positive states that belong to grade d+1.

**Theorem 1.20 (The bracket adds shifted degree).**

Lean statement: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_homogeneous`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_homogeneous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any grading G and positive sector P, if x belongs to homogeneous degree d and y to homogeneous degree e, then [x,y] belongs to homogeneous degree d+e.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.Classes`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.PositiveSector`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.ambientC1_le`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracketMap`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_homogeneous`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.bracket_mk`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.c1`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.conformal_class_central`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.homogeneousClasses`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieAlgebraComplexClasses`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.instLieRingClasses`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveCarrier`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.positiveProduct`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.sectorOfGrading`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_grade`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.translation_mem_c1`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_left`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_c1_right`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.zero_mode_derivation`
- Dependency: [D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction](GradeThreeTraceReduction.md)
- Dependency: [D5/S3/VertexAlgebra/StateField/SkewSymmetry](SkewSymmetry.md)
