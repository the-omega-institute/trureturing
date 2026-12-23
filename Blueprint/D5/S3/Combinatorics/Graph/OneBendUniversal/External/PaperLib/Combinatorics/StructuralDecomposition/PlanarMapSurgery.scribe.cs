using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class PlanarMapSurgeryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSurgery.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The planar-map chord insertion places an edge between two distinct nonadjacent vertices of the same facial orbit, using the corresponding dart positions to split the orbit. Its construction satisfies the rotation and Euler conditions of a planar map.",
        H("Adding a face chord"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "addChord"),
                H("Adding a face chord"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The planar-map chord insertion places an edge between two distinct nonadjacent vertices of the same facial orbit, using the corresponding dart positions to split the orbit. Its construction satisfies the rotation and Euler conditions of a planar map."))), DescribeRole.Definition))));
}
