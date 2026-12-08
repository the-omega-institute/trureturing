using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite69Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison at degree 69.",
        H("Dencil's endpoint minimum at degree 69"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-degree-69"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69"),
                H("The degree-69 endpoint minimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,69)(−1) ≤ Q(α,69)(x). "
                    + "This is the degree-69 case of Conjecture 24.1 in "
                    + "arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The packed replay checks the signed integer convolution and the coefficient "
                + "tables. Four batches verify all 137 parameter rows, indexed 0 through 136, "
                + "using scaled Bernstein coefficients and the shortened midpoint recurrence "
                + "with subdivision depth at most eight. Endpoint certificate soundness gives "
                + "the comparison on the full real intervals, including α = 2 and both "
                + "comparison endpoints.")))));
}
