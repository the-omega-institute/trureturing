using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class PlanarMapChordCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChordCore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Given a finite two-connected planar map, two darts on a common face and a chord joining their first vertices, with neither orientation of the chord lying on that face, there is a chord split of the map along this edge.",
        H("Splitting a face by an existing chord"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "splitAlongChord"),
                H("Splitting a face by an existing chord"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Given a finite two-connected planar map, two darts on a common face and a chord joining their first vertices, with neither orientation of the chord lying on that face, there is a chord split of the map along this edge."))), DescribeRole.Theorem))));
}
