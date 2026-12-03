using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithSums;

internal sealed class HannaFloorPrefixEstimatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithSums/HannaFloorPrefixEstimates.";
    private static readonly LibraryNoteRef Hanna =
        LibraryNoteRef.Create("D5/L/Asymptotics/hanna2002a075885");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite prefix estimates for Hanna's floor products and their weighted root limits.",
        H("Hanna's floor prefix products"),
        Blocks(
            Paragraph(Text("For each natural n, the prefix of length m multiplies floor(n/k) "
                + "over 1 through m. The empty product is one. Let P(n) be the prefix of "
                + "length n and let a(n) be the sum of all prefixes. The constant c is the "
                + "sum of log(j)/(j*(j+1)) over positive j, as in OEIS A075885 revision 28.")),
            Node("plateauAndExponential", "Sharp plateau and exponential comparison",
                "Write h=floor(n/2) and g=floor(n/3). The factors from h+1 through n "
                + "equal one, so the last n-h+1 prefixes all equal P(n). The normalized "
                + "deficit n-h+2-a(n)/P(n) lies in (0, 2^(g-h)]. Every factor from g+1 "
                + "through h equals two and halves the deficit. The bound at g is one. It follows that "
                + "a(n) is asymptotic to (n/2) times P(n). Each prefix is at most n^m/m!, "
                + "giving a(n) at most exp(n). The normalized roots tend to exp(c-1). "
                + "The logarithmic increments divided by their indices are bounded by a "
                + "telescoping series of sum one, with strict inequality at the first term.",
                DescribeRole.Theorem),
            Node("logarithmicBounds", "Threshold identity and finite logarithmic errors",
                "The log of each quotient expands as a telescoping sum of increments "
                + "log(j/(j-1)). Each increment occurs floor(n/j) times. Rounding loses "
                + "at most the sum of increments, which is log(n). The omitted tail of "
                + "the increment series divided by the indices is at most 1/n. For n>0, "
                + "log(P(n)) lies between n*c-log(n)-1 and n*c. The bounds "
                + "P(n) <= a(n) <= (n+1)*P(n) put log(a(n)) between the same lower bound "
                + "and n*c+log(n+1).",
                DescribeRole.Theorem),
            Node("weightedSum", "Geometrically weighted prefixes",
                "The name of OEIS A208060 revision 13 uses weight 2^m at length m. "
                + "The same expression here uses a real base t.", DescribeRole.Definition),
            Node("printedSum", "Prefixes with factors weighted inside the product",
                "The formula in OEIS A208060 revision 13 places 2^k inside the "
                + "k-th factor. The resulting weight at length m is 2^(m*(m+1)/2).",
                DescribeRole.Definition),
            Node("weightedRootLimits", "Limits for the two weighted sums",
                "For t at least one, the geometric sum is bounded below by its last "
                + "term and above by t^n times a(n). The factor n+1 in the bound for "
                + "a(n)/P(n) has root tending to one, so the limit is t*exp(c). The "
                + "last term of the printed sum gives a root at least 2^((n+1)/2) "
                + "for each positive n, so its roots tend to positive infinity.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("hanna-floor-prefix-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Hanna), Blocks(Paragraph(Text(prose))), role);
}
