using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External;

internal sealed class CanonicalOuterDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/CanonicalOuter.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/eppstein2024canonicalordering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every finite two-connected planar map with at least four vertices whose nonouter faces are triangles has an outer vertex distinct from both ends of a prescribed outer dart, such that every edge from that vertex to another outer vertex lies on the outer face in one of its two orientations.",
        H("Existence of a peelable outer vertex"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "exists_chordless_outer_vertex"),
                H("Existence of a peelable outer vertex"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every finite two-connected planar map with at least four vertices whose nonouter faces are triangles has an outer vertex distinct from both ends of a prescribed outer dart, such that every edge from that vertex to another outer vertex lies on the outer face in one of its two orientations."))), DescribeRole.Theorem))));
}
