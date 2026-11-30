using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedWindowsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Faces of the original cyclic stacked complexes",
        H("Faces of the original cyclic stacked complexes"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-small-window-faces"),
            DeclarationHandle.Create($"{Module}.face_of_small_window"),
            H("Short windows support all small faces"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "A nonempty support with at most D minus one vertices lies in a facet if it fits in a window of span D. "
                + "When the support contains the entire interior of the window, advance the window and omit its former right endpoint."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-stacked-rightmost"),
                DeclarationHandle.Create($"{Module}.face_existsUnique_rightmost"),
                H("A face has a rightmost vertex independent of its containing window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "If the cycle size exceeds twice the window span, the short clockwise distances order a face consistently across its containing windows. "
                    + "This makes the rightmost choice used in the complement rows well-defined."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-stacked-old-vertex-undominated"),
                DeclarationHandle.Create($"{Module}.old_vertex_undominated"),
                H("Every original vertex is undominated"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "The two windows extending in opposite directions from a vertex intersect only at that vertex. "
                    + "The endpoint facets in those windows witness the absence of domination."))),
                DescribeRole.Theorem))));
}
