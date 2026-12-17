using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite67To71Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison for odd degrees 67 through 71.",
        H("Dencil's endpoint minimum from degree 67 through 71"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-odd-endpoint-minimum-67-to-71"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71"),
                H("Odd degrees from 67 through 71"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every odd natural number n with 67 ≤ n ≤ 71, every real α with "
                    + "1 < α ≤ 2, and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial "
                    + "satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the finite degree range "
                    + "from Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The analytic threshold theorem gives the inequality for every odd n ≥ 67. "
                + "Writing t = α−1 and x = −cos u, the proof separates the oscillatory "
                + "estimate at (n+t)u = 3 and bounds the smooth error on the unit disk "
                + "using the reciprocal moduli of the two complex phase factors. "
                + "On x ≥ 3/4 it uses the finite Chebyshev partial-sum bound.")),
            Paragraph(Text(
                "The earlier independent certificates for 67, 69, and 71 remain available "
                + "in the degree-specific modules. They certify 133, 137, and 141 "
                + "parameter rows, respectively.")))));
}
