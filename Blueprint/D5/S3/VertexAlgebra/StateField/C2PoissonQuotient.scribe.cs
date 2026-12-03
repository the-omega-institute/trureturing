using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C2PoissonQuotientDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C2PoissonQuotient.";

    private static DocumentBlock Result(string id, string selector, string title, string statement,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("c-two-poisson-" + id),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual C2 Poisson quotient",
        H("The actual C2 Poisson quotient"),
        Blocks(
            Paragraph(Text("Let F be an arbitrary complex StateFieldVertexAlgebra. Its state-field map, vacuum, translation T, creation, lower truncation, locality and finite-support integer Borcherds identity determine the construction. Write a_(n)b for the coefficient of z^(-n-1) in Y(a,z)b. Define C2 to be the complex linear span of a_(-2)b for all states a and b. The definition imposes no positivity, homogeneity or pre-existing ideal condition.")),
            Paragraph(Text("Creation at mode minus two gives T(a)=a_(-2)vacuum. The iterate against the vacuum gives (Ta)_(n)b=-n a_(n-1)b for negative n. Induction and characteristic zero put every product a_(n)b with n at most minus two in C2. These statements concern the literal span, rather than a closure supplied as a premise.")),
            Paragraph(Text("Borcherds at (p,q,r)=(-1,-2,0) expresses a_(-1)(u_(-2)v) as u_(-2)(a_(-1)v) plus a finite sum whose outside modes are at most minus three. Thus mode minus one preserves C2 in its second argument. The ordinary zero mode is a derivation of every mode product, so it preserves C2 generators and their span. Skew symmetry modulo translations gives a_(-1)b=b_(-1)a and a_(0)b=-b_(0)a in the quotient, supplying stability in the first argument too.")),
            Paragraph(Text("The iterate at (0,-1,-1) has leading term a_(-1)(b_(-1)c). Every remaining term has an outside mode at most minus two, so the quotient normal product is associative. The vacuum is its unit. The quotient is therefore a Mathlib CommRing and a complex Algebra. The zero-mode product is complex bilinear, alternating and satisfies Jacobi, giving Mathlib LieRing and LieAlgebra instances. Borcherds at (0,-1,0) proves the Leibniz identity for these same multiplication and bracket operations. Together these are the C2 Poisson algebra, without a pre-assumed Poisson structure.")),
            Paragraph(Text("Let P be the existing PositiveSector: it is closed under T and modes zero and minus one, and the vacuum line together with P spans V. Translation of every state is positive. The identity (Ta)_(-1)b=a_(-2)b and the vacuum-plus-positive decomposition of b prove C2 contained in C1. Let m be the image of P in V/C2. Multiplication by an arbitrary quotient class preserves m, since its representative is a scalar vacuum plus a positive state. The complex span of xy for x,y in m is exactly the ordinary ideal square m squared. Leibniz proves that this square is a Lie ideal in m.")),
            Paragraph(Text("The image of ambient C1 in V/C2 is precisely that product span: translations map to zero and positive normal products map to products of positive classes. Since C2 is contained in C1, the composite P to m to m/m squared has kernel C1. It is surjective, so the first isomorphism theorem gives P/C1 isomorphic to m/m squared. The representative zero-mode formulas show that the isomorphism is a Lie isomorphism for the existing positive C1 construction and the first-order Poisson bracket.")),
            Paragraph(Text("For the geometric interpretation at the vacuum point, supply a linear vacuum coefficient with value one on the vacuum and value zero on P. This is an independent splitting hypothesis; spanning alone does not supply it. Its multiplicativity follows by splitting both inputs and using positive normal-product closure. It kills C2 and descends to an algebra augmentation V/C2 to the complex numbers, whose kernel is exactly m. Every Poisson bracket has augmentation zero. Thus the Lie equivalence identifies the positive C1 quotient with the Poisson cotangent Lie algebra at this augmentation point. No C2 cofiniteness, dimension statement, conformal grading, VOA existence or analytic hypothesis is inferred.")),
            Result("span", "c2", "The literal C2 span", "The complex span of a_(-2)b over arbitrary pairs of ambient states.", DescribeRole.Definition),
            Result("quotient", "Quotient", "The C2 quotient module", "The state space modulo the literal C2 span.", DescribeRole.Definition),
            Result("stability", "mode_stability", "Stability in both arguments", "If b lies in C2, then a_(-1)b, b_(-1)a, a_(0)b and b_(0)a all lie in C2, for every ambient state a."),
            Result("product", "normalProduct", "The descended normal product", "The bilinear multiplication on V/C2 obtained from mode minus one.", DescribeRole.Definition),
            Result("bracket", "bracketMap", "The descended zero-mode bracket", "The bilinear bracket on V/C2 obtained from the ordinary mode zero.", DescribeRole.Definition),
            Result("product-mk", "normalProduct_mk", "Normal products on representatives", "The descended product of class(a) and class(b) is class(a_(-1)b)."),
            Result("bracket-mk", "bracket_mk", "Brackets on representatives", "The descended bracket of class(a) and class(b) is class(a_(0)b)."),
            Result("ring", "quotientRing", "The commutative ring", "The actual quotient normal product is unital, commutative and associative, with its existing quotient additive group.", DescribeRole.Definition),
            Result("algebra", "quotientAlgebra", "The complex algebra", "The inherited complex scalar multiplication is compatible with the quotient ring product.", DescribeRole.Definition),
            Result("lie-ring", "instLieRingQuotient", "The quotient Lie ring", "The actual quotient zero-mode bracket is alternating and satisfies the Jacobi identity.", DescribeRole.Definition),
            Result("lie-algebra", "instLieAlgebraComplexQuotient", "The complex Lie algebra", "The zero-mode Lie bracket is compatible with the inherited complex scalar multiplication.", DescribeRole.Definition),
            Result("leibniz", "leibniz", "The Poisson Leibniz identity", "For every x,y,z in V/C2, [x,yz]=[x,y]z+y[x,z], with the actual zero-mode bracket and normal-product multiplication."),
            Result("positive", "positiveImage", "The positive image Lie algebra", "The image of the positive sector in the actual C2 quotient, closed under the zero-mode bracket.", DescribeRole.Definition),
            Result("ideal", "positiveIdeal", "The positive image ring ideal", "Multiplication by every quotient element preserves the positive image.", DescribeRole.Definition),
            Result("square", "squareSpan", "Products of positive classes", "The complex span of products xy with both x and y in the positive image.", DescribeRole.Definition),
            Result("square-identity", "squareSpan_eq_ideal_square", "The ordinary ideal square", "The product span is exactly the restriction to complex scalars of the ordinary ring ideal square of the positive image."),
            Result("square-lie", "squareLieIdeal", "The square as a Lie ideal", "The positive-image bracket preserves its product square by Leibniz.", DescribeRole.Definition),
            Result("cotangent", "Cotangent", "First-order Poisson classes", "The positive image modulo its ordinary ideal square, carrying the induced Lie algebra structure.", DescribeRole.Definition),
            Result("c1-equivalence", "c1CotangentEquiv", "The natural C1 cotangent Lie equivalence", "The existing positive C1 Lie quotient is naturally isomorphic to the positive image modulo its square. The map sends the C1 class of a to the cotangent class of its C2 class.", DescribeRole.Definition),
            Result("coefficient", "VacuumCoefficient", "The independent vacuum splitting", "A complex linear functional taking the vacuum to one and vanishing on the positive sector.", DescribeRole.Definition),
            Result("augmentation", "augmentation", "The derived algebra augmentation", "The vacuum coefficient descends to a complex algebra map from V/C2 to the complex numbers; multiplicativity is proved from the actual modes.", DescribeRole.Definition),
            Result("kernel", "augmentation_kernel", "The augmentation kernel", "A quotient class has vacuum coefficient zero if and only if it lies in the positive image."),
            Result("poisson-point", "augmentation_bracket", "The augmentation is Poisson", "The augmentation sends every Poisson bracket to zero, so all Hamiltonian derivations vanish at the vacuum augmentation point."))));
}
