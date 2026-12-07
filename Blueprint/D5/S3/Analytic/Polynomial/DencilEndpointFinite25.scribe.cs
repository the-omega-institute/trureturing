using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite25Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison at degree 25.",
        H("Dencil's endpoint minimum at degree 25"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-degree-25"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite25.endpoint_minimum_degree_25"),
                H("The degree-25 endpoint minimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every real α with 1 < α ≤ 2 and every real x with −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,25)(−1) ≤ Q(α,25)(x). "
                    + "This is the degree-25 case of Conjecture 24.1 in "
                    + "arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The packed replay checks the signed integer convolution and the coefficient "
                + "tables. One batch verifies all 49 parameter rows, indexed 0 through 48, "
                + "using scaled Bernstein coefficients and the shortened midpoint recurrence "
                + "with subdivision depth at most eight. Endpoint certificate soundness gives "
                + "the comparison on the full real intervals, including α = 2 and both "
                + "comparison endpoints.")))));
}
