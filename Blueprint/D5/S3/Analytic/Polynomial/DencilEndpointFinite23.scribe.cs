using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite23Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison for odd degrees from three through 23.",
        H("Dencil's endpoint minimum through degree 23"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-odd-endpoint-minimum-le-23"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23"),
                H("Odd degrees from three through 23"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd natural number n with 3 ≤ n ≤ 23, every real α with "
                    + "1 < α ≤ 2, and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial "
                    + "satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the indicated finite range "
                    + "of Conjecture 24.1 in arXiv:2612.04540v1."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For 1 < α < 2, the variables t = (α−1)/(2−α) and y = (x+1)/2 range over "
                + "t > 0 and 0 ≤ y ≤ 1. Factoring out x+1 makes the endpoint difference "
                + "a polynomial secant in y. Clearing the parameter denominators and subtracting "
                + "a positive margin reduces the comparison to nonnegativity of the coefficient "
                + "polynomials of the powers of t.")),
            Paragraph(Text(
                "For each odd degree from five through 23, the integer checker verifies those "
                + "coefficient polynomials using scaled Bernstein coefficients and dyadic "
                + "subdivision of the closed unit interval. The exact degree-three difference "
                + "gives the first case. At α = 2 the sign polynomial is constant.")))));
}
