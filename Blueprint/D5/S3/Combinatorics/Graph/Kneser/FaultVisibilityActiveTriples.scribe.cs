using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityActiveTriplesDocument : IScribeDocumentDefinition
{
    private const string Statement =
        "Deleting a universal vertex preserves the internal edge count of each surviving " +
        "triple and removes exactly three edges that touch it.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Statement,
        H("Active triples after deleting a universal vertex"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-active-triple-deletion"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples.cap_induce_without_universal"),
                H("Transport of the active-triple cap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Suppose every triple spanning at most one edge touches at most c + 3 edges. After deleting a universal vertex, every triple spanning at most one edge touches at most c edges.")),
                    Paragraph(Text(Statement)),
                    Paragraph(Text("Adjacency within a surviving triple is inherited. Each of its three vertices loses one neighbor, and the sum of the three degrees counts each internal edge twice. Subtracting the internal edge count gives the touching count and hence the residual cap."))),
                DescribeRole.Theorem))));
}
