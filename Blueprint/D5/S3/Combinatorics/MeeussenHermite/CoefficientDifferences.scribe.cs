using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeeussenHermite;

internal sealed class CoefficientDifferencesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/govindarajan2012higher");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Forward differences of the reversed free-quadratic products vanish strictly above the coefficient deficit. The top differences satisfy the physicists Hermite recurrence.",
        H("Deficit coefficients and Hermite differences"),
        Blocks(
            Node("coefficientdifferences-reciprocalproduct", "Reversed free quadratic product", "reciprocalProduct",
                "For exclusions b and length q, multiply 1+X-2(b+i)X² for i from zero through q-1. The empty product is one.", DescribeRole.Definition),
            Node("coefficientdifferences-deficit", "Coefficient of a deficit", "deficit",
                "The coefficient of X^d in the reversed product of length q.", DescribeRole.Definition),
            Node("coefficientdifferences-deficit-zero", "Constant term", "deficit_zero",
                "Every reversed free-quadratic product has constant coefficient one.", DescribeRole.Theorem),
            Node("coefficientdifferences-deficit-diff-zero", "Difference order bound", "deficit_diff_zero",
                "For all b,d,k,x, if d<k then the k-th forward difference of q ↦ deficit(b,d,q), evaluated at x, is zero. Multiplying by the next quadratic factor gives the coefficient recurrence, and the discrete product rule controls the increasing affine factor.", DescribeRole.Theorem),
            Node("coefficientdifferences-topdifference", "Top forward difference", "topDifference",
                "The d-th forward difference of the deficit-d sequence at zero.", DescribeRole.Definition),
            Node("coefficientdifferences-topdifference-step", "Top recurrence", "topDifference_step",
                "For each b, the top differences satisfy h_(d+2)=h_(d+1)-2(d+1)h_d. Their values do not depend on the starting point of the difference.", DescribeRole.Theorem),
            Node("coefficientdifferences-physicistshermite", "Physicists Hermite normalization", "physicistsHermite",
                "The rational polynomials start with H_0=1 and H_1=2X, and satisfy H_(n+2)=2X H_(n+1)-2(n+1)H_n.", DescribeRole.Definition),
            Node("coefficientdifferences-topdifference-hermite", "Hermite values", "topDifference_hermite",
                "For every b,n the top difference equals H_n(1/2), using both initial values and the recurrence.", DescribeRole.Theorem),
            Node("coefficientdifferences-shifted-deficit-diff-zero", "Falling-factorial cancellation", "shifted_deficit_diff_zero",
                "For p+d<n the nth forward difference at zero of m ↦ (m descending p) deficit(b,d,m-p) is zero. The Gregory-Newton expansion of the deficit truncates at d. Multiplying by the descending factorial shifts each binomial-basis term into degree at most p+d. The factor is zero when m<p.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
