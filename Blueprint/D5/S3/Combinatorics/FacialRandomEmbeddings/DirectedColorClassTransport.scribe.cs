using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class DirectedColorClassTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact quotienting of directed class constraints across seams",
        H("Transport all directed class constraints"),
        Blocks(
            Describe.Lean(DescribeId.Create("quotient-seam-classes"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DirectedColorClassTransport.exact_sewn_relation"),
                H("Transport all directed class constraints"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Discard the arrows internal to each known class, carrying every seam endpoint to its exact class. Both directions of the resulting connectivity equivalence are proved by expanding actual representative-to-flag chains. Arbitrary color palettes and raw pins transport without loss."))),
                DescribeRole.Theorem))));
}
