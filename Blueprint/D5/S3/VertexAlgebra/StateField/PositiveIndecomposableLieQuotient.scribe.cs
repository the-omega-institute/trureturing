using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class PositiveIndecomposableLieQuotientDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/PositiveIndecomposableLieQuotient.";

    private static DocumentBlock Result(string id, string selector, string title, string statement,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("positive-indecomposable-" + id),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Lie algebra of positive strong-generator classes",
        H("The Lie algebra of positive strong-generator classes"),
        Blocks(
            Paragraph(Text("Let F be a complex StateFieldVertexAlgebra, with its actual state-field map, vacuum, translation T and full finite-support Borcherds identity. Write a_(n)b for the coefficient of z^(-n-1) in Y(a,z)b. The bracket uses the ordinary mode a_(0)b. It does not use the weight-dependent operator a_(wt(a)-1).")),
            Paragraph(Text("A positive sector P is a submodule closed under T, the ordinary zero mode and the normal product a_(-1)b, such that the vacuum line and P span the whole state space. Define C1 as the linear span of T(a), for a in P, and a_(-1)b, for a,b in P. Both generators lie in P. The indecomposable space is P/C1, with the ambient span pulled back along the inclusion of P.")),
            Paragraph(Text("Borcherds at (p,q,r)=(0,n,0) reduces both finite-support sums to their zeroth terms and says that a_(0) is a derivation of every mode product. Translation covariance at n=0 says that a_(0) commutes with T. Consequently a_(0) preserves each C1 generator and its span when a is positive. Skew symmetry says that a_(0)b+b_(0)a is a sum of translation terms. Every translated state is in C1: decompose it into its vacuum and positive parts, and use T(vacuum)=0. This proves stability in the first argument too. Neither C1 stability nor a quotient Lie identity is a premise.")),
            Paragraph(Text("The descended bilinear operation is [class(a),class(b)]=class(a_(0)b). Skew symmetry and characteristic zero give alternation; the n=0 derivation identity gives Jacobi in Leibniz form. Thus these classes carry Mathlib LieRing and complex LieAlgebra instances, which can be inferred by a downstream theorem. If a positive conformal state omega satisfies omega_(0)=T, its class is central.")),
            Paragraph(Text("For the repository Grading interface, take P to be the supremum of all strictly positive integral grades. Assume the vacuum has grade zero, grade zero is contained in the vacuum line, and all grades span the state space. Negative grades are already zero in that interface. Creation and mode grading give T(V_h) contained in V_(h+1), and nonpositive modes preserve the positive span. These facts construct the positive-sector adapter. The image of V_(d+1) in the quotient has shifted degree d, and the bracket of degrees d,e lies in degree d+e. The grading interface supplies mode shifts and spanning; no direct-sum decomposition or independence of the homogeneous images is asserted.")),
            Paragraph(Text("For the conditional c=72 strong-generation program, supply the actual VOA state-field algebra and these grading hypotheses. The result then supplies the Lie algebra on its standard positive C1 classes and the homogeneous zero-mode operation. It proves no existence of such a VOA, strong-generation cutoff, dimension formula, transfer-surjectivity statement, analytic CFT or Monster action.")),
            Result("derivation", "zero_mode_derivation", "Borcherds gives the zero-mode derivation",
                "For every integer n and all ambient states a,b,c, a_(0)(b_(n)c)=(a_(0)b)_(n)c+b_(n)(a_(0)c)."),
            Result("sector", "PositiveSector", "The positive-sector adapter",
                "The carrier is a complex submodule; T, mode zero and mode minus one preserve it. Every ambient state is a scalar multiple of the vacuum plus a state in the carrier.", DescribeRole.Definition),
            Result("ambient", "ambientC1", "The ambient standard C1 span",
                "The span consists of translations of positive states and mode minus one products of two positive states.", DescribeRole.Definition),
            Result("c-one", "c1", "C1 inside the positive sector",
                "Pull the ambient C1 submodule back along the inclusion of the positive sector.", DescribeRole.Definition),
            Result("classes", "Classes", "Positive indecomposable classes",
                "The complex module obtained by quotienting the positive sector by its C1 submodule.", DescribeRole.Definition),
            Result("positive", "ambientC1_le", "C1 lies in the positive sector",
                "Translation closure and normal-product closure put the entire ambient C1 span in P."),
            Result("translation", "translation_mem_c1", "Every translated state lies in C1",
                "For every ambient state v, T(v) lies in the standard C1 span, because translation kills its vacuum component."),
            Result("right", "zero_mode_c1_right", "C1 stability in the second argument",
                "If a belongs to P and b belongs to ambient C1, then a_(0)b belongs to ambient C1."),
            Result("left", "zero_mode_c1_left", "C1 stability in the first argument",
                "If a belongs to ambient C1 and b belongs to P, then a_(0)b belongs to ambient C1. Skew symmetry reduces this to stability in the second argument."),
            Result("product", "positiveProduct", "The actual product on positive representatives",
                "The bilinear ordinary zero-mode product restricted to P in both inputs and output.", DescribeRole.Definition),
            Result("bracket", "bracketMap", "The bilinear descended bracket",
                "The actual zero-mode product descends in both inputs to P/C1 by the two proved C1 stability properties.", DescribeRole.Definition),
            Result("representatives", "bracket_mk", "The representative formula",
                "For a,b in P, the bracket of their quotient classes is the quotient class of their actual ordinary zero-mode product a_(0)b."),
            Result("lie-ring", "instLieRingClasses", "The quotient Lie ring",
                "Bilinearity descends from the state-field modes, alternation follows from skew symmetry, and Jacobi follows from Borcherds at (0,0,0).", DescribeRole.Definition),
            Result("lie-algebra", "instLieAlgebraComplexClasses", "The complex Lie algebra",
                "The quotient Lie bracket is complex bilinear, giving a LieAlgebra instance over the complex numbers.", DescribeRole.Definition),
            Result("central", "conformal_class_central", "The conformal class is central",
                "For any omega in P with ordinary zero-mode operator equal to T and any quotient class x, [class(omega),x]=0."),
            Result("positive-grades", "positiveCarrier", "The span of positive homogeneous states",
                "The supremum of grade h over all integers h>0.", DescribeRole.Definition),
            Result("translation-grade", "translation_grade", "Translation raises weight by one",
                "If the vacuum belongs to grade zero and a belongs to grade h, then T(a) belongs to grade h+1, by creation at mode minus two and the grading law."),
            Result("grading-sector", "sectorOfGrading", "Constructing the positive sector from grading",
                "If the vacuum has grade zero, grade zero lies in its span and the grades span V, the strictly positive grades form a PositiveSector for F.", DescribeRole.Definition),
            Result("homogeneous", "homogeneousClasses", "The shifted homogeneous class subspaces",
                "For an integral degree d, take the image in P/C1 of the positive states that belong to grade d+1.", DescribeRole.Definition),
            Result("degree", "bracket_homogeneous", "The bracket adds shifted degree",
                "For any grading G and positive sector P, if x belongs to homogeneous degree d and y to homogeneous degree e, then [x,y] belongs to homogeneous degree d+e."))));
}
