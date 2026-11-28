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
        "Fourth-root spectral transfer derivative, qubit mixing, and a dimension-independent lower bound.",
        H("Fourth-root spectral transfer"), Blocks(
            Paragraph(Text("This spectral calculation concerns the single embedding of Gibilisco and Isola in Conjecture 4.2, arXiv:math-ph/0407007v2, Section 4.3. The geometric identification of the ratio with the scalar curvature of the pullback metric is a separate assertion.")),
            Node("fourthRoot", "Mass embedding", "The embedding sends a real mass a to a^(1/4) using the real power.",
                DescribeRole.Definition),
            Node("moment", "Pair power sums", "The moment of degree j is x^j + y^j plus the sum of z_i^j over the remaining roots.",
                DescribeRole.Definition),
            Node("numerator", "Spectral numerator", "For dimension n and power sums s_j, set T = 2 n s_2 + s_1^2 and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2. The numerator is (T^2 - Q) s_6 - 6 T s_8 + 18 s_10.",
                DescribeRole.Definition),
            Node("pairRatio", "Spectral ratio with two variable masses",
                "For a and b the variable masses, take their fourth roots and append the fixed roots z. Write s_j for the sum of jth powers of all n roots, T = 2 n s_2 + s_1^2, and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2. The ratio is ((T^2 - Q) s_6 - 6 T s_8 + 18 s_10) / (16 s_6^2).",
                DescribeRole.Definition),
            Node("transferPolynomial", "Polynomial factor of the derivative",
                "The two variable roots are x and y. Let N be the numerator of the ratio. Replace the variation of each power sum by its cleared pair derivative divided by x - y. The product rule gives the factor s_6 times the variation of N minus 2 N times the variation of s_6.",
                DescribeRole.Definition),
            Node("transferPolynomial_zero_rest", "Evaluation with a single variable root",
                "With m remaining root slots, all zero, and second variable root zero, the transfer polynomial at any real first root x is (8m+4)x^17."),
            Node("pairRatio_hasDerivAt", "Exact derivative along an equalizing transfer",
                "At a transfer parameter t for which both masses a-t and b+t are positive, let x and y be their fourth roots. The derivative of the ratio is (x - y) times the transfer polynomial divided by 64 x^3 y^3 s_6^3. This holds for an arbitrary finite vector of fixed real roots and includes x = y."),
            Node("qubitPolynomial_pos", "Polynomial positivity in dimension two",
                "With no remaining roots, the transfer polynomial is strictly positive for x > 0 and y > 0."),
            Node("qubit_strict_mix", "Strict increase under qubit mixing",
                "With no remaining roots, let a > b > 0 and 0 < w < 1. The ratio strictly increases when the pair (a,b) is replaced by ((1-w)a+wb,(1-w)b+wa). The two-variable transfer polynomial factors into 4(x+y) times a degree-sixteen polynomial with positive coefficients. The derivative is positive before the midpoint, and interchanging the two masses covers weights above one half."),
            Node("transferPolynomial_lower_bound", "Lower bound in dimension at least three",
                "For nonnegative roots x, y and z with at least one fixed root slot, the transfer polynomial is at least 12(x^17 + y^17) plus 36x^2 y^2 (x+y) times the sum of z_i^8 (xy-z_i^2)^2. Subtract the lower bound and write p_j for the jth power sum of the fixed roots. The diagonal terms of products of power sums give five nonnegative differences. After one coefficient is set aside, the remaining polynomial has nonnegative coefficients in these differences, the roots x and y, the dimension minus three, and p_1, p_2, p_6 and p_10. The isolated coefficient multiplies x^3 y^3 (x+y). It is nonnegative by expanding over a distinguished fixed root and applying the same power-sum inequality on the remaining index set.")),
        []));
}
