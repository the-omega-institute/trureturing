using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite67Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison at degree 67.",
        H("Dencil's endpoint minimum at degree 67"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-degree-67"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite67.endpoint_minimum_degree_67"),
                H("The degree-67 endpoint minimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,67)(−1) ≤ Q(α,67)(x). "
                    + "This is the degree-67 case of Conjecture 24.1 in "
                    + "arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The packed replay checks the signed integer convolution and the coefficient "
                + "tables. Four batches verify all 133 parameter rows, indexed 0 through 132, "
                + "using scaled Bernstein coefficients and the shortened midpoint recurrence "
                + "with subdivision depth at most eight. Endpoint certificate soundness gives "
                + "the comparison on the full real intervals, including α = 2 and both "
                + "comparison endpoints.")),
            Paragraph(Text(
                "The companion range reduction uses this degree-67 result directly and requires "
                + "the fuel-eight checker result at either remaining odd degree, 69 or 71. "
                + "Those two checker results complete the original odd-degree comparison "
                + "on 67 ≤ n ≤ 71.")))));
}
