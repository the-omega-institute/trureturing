using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlphaGeometry;

internal sealed class FourthRootSpectralTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.";
    private const string Source = "D5/L/Geometry/gibiliscoisola2005scalarcurvature";

    private static DocumentBlock Node(string name, string title, string text,
        DescribeRole role = DescribeRole.Theorem) => Describe.Lean(
        DescribeId.Create("fourth-root-spectral-transfer-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
        Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth-root spectral transfer derivative and strict qubit mixing.",
        H("Fourth-root spectral transfer"), Blocks(
            Paragraph(Text("This spectral calculation concerns the single embedding of Gibilisco and Isola in Conjecture 4.2, arXiv:math-ph/0407007v2, Section 4.3. The geometric identification of the ratio with the scalar curvature of the pullback metric is a separate assertion.")),
            Node("pairRatio", "Spectral ratio with two variable masses",
                "For a and b the variable masses, take their fourth roots and append the fixed roots z. Write s_j for the sum of jth powers of all n roots, T = 2 n s_2 + s_1^2, and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2. The ratio is ((T^2 - Q) s_6 - 6 T s_8 + 18 s_10) / (16 s_6^2).",
                DescribeRole.Definition),
            Node("transferPolynomial", "Polynomial factor of the derivative",
                "The two variable roots are x and y. Let N be the numerator of the ratio. Replace the variation of each power sum by its cleared pair derivative divided by x - y. The product rule gives the factor s_6 times the variation of N minus 2 N times the variation of s_6.",
                DescribeRole.Definition),
            Node("pairRatio_hasDerivAt", "Exact derivative along an equalizing transfer",
                "At a transfer parameter t for which both masses a-t and b+t are positive, let x and y be their fourth roots. The derivative of the ratio is (x - y) times the transfer polynomial divided by 64 x^3 y^3 s_6^3. This holds for an arbitrary finite vector of fixed real roots and includes x = y."),
            Node("qubit_strict_mix", "Strict increase under qubit mixing",
                "With no remaining roots, let a > b > 0 and 0 < w < 1. The ratio strictly increases when the pair (a,b) is replaced by ((1-w)a+wb,(1-w)b+wa). The two-variable transfer polynomial factors into 4(x+y) times a degree-sixteen polynomial with positive coefficients. The derivative is positive before the midpoint, and interchanging the two masses covers weights above one half.")),
        []));
}
