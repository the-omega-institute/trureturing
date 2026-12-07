using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilEndpointFinite67To75Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/dencil2026boundarymodulus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint comparison for odd degrees 67 through 75.",
        H("Dencil's endpoint minimum from degree 67 through 75"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-odd-endpoint-minimum-67-to-75"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilEndpointFinite67To75.odd_endpoint_minimum_67_to_75"),
                H("Odd degrees from 67 through 75"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "For every odd natural number n with 67 ≤ n ≤ 75, every real α with "
                    + "1 < α ≤ 2, and every real x with −1 ≤ x ≤ 1, Dencil's sign polynomial "
                    + "satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the finite degree range "
                    + "from Conjecture 24.1 in arXiv:2612.04540v1, §24, p. 42."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The five complete certificate families use four contiguous fuel-eight batches "
                + "for each degree. Their ranges contain 133, 137, 141, 145, and 149 rows, "
                + "for 705 parameter rows in total. The shared packed support checks the signed "
                + "radix identities, dense coefficient tables, Bernstein transforms, and midpoint "
                + "subdivisions in the kernel.")),
            Paragraph(Text(
                "Each successful degree checker is transported by endpoint certificate soundness "
                + "to the full real parameter and comparison intervals. The theorem covers this "
                + "finite range and leaves the complete odd-degree conjecture to its receiver.")))));
}
