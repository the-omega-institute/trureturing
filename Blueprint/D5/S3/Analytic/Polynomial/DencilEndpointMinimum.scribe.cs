using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointMinimumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Polynomial/DencilEndpointMinimum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sign polynomial and its degree-three and parameter-two cases.",
        H("Dencil's sign polynomial"),
        Blocks(
            Paragraph(Text(
                "For the terminating hypergeometric polynomial with parameters −α, −n, and "
                + "1−α−n, write cⱼ for its coefficient of degree j. The signed lag βₖ "
                + "is the negative sum of cⱼcⱼ₊ₖ over 1 ≤ j ≤ n−k. The sign polynomial Q(α,n) "
                + "is the sum of kβₖUₖ₋₁ over 1 ≤ k < n, where U is the second-kind Chebyshev "
                + "polynomial. This is the sign convention in Sections 19 and 24 of arXiv:2612.04540v1.")),
            Theorem("cubic_difference", "Exact difference in degree three",
                "For α > 1 and every real x, Q(α,3)(x) − Q(α,3)(−1) equals "
                + "12α(α−1)(2−α)(x+1)/((α+1)(α+2)²). Only the second lag contributes "
                + "to the difference because the first multiplies a constant."),
            Theorem("cubic_endpoint_minimum", "Degree-three endpoint minimum",
                "For 1 < α ≤ 2 and x ≥ −1, the factors in the degree-three formula "
                + "give Q(α,3)(−1) ≤ Q(α,3)(x)."),
            Theorem("Q_param_two", "The sign polynomial at parameter two",
                "For n ≥ 2, Q(2,n) is the constant polynomial with value 2n(n−1)/(n+1)². "
                + "The coefficients above degree two vanish, so only the first lag survives.")
        )));

    private static DocumentBlock Theorem(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("dencil-endpoint-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
