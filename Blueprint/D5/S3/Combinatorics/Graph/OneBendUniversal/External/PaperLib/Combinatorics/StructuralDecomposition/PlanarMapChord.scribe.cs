using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class PlanarMapChordDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapChord.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a finite two-connected planar map, if the face orbit through a dart is not fixed by the third power of facial succession and its first and third boundary vertices are adjacent, the second and fourth boundary vertices are not adjacent.",
        H("Excluding simultaneous crossing face diagonals"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "not_adj_of_face_quad"),
                H("Excluding simultaneous crossing face diagonals"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("In a finite two-connected planar map, if the face orbit through a dart is not fixed by the third power of facial succession and its first and third boundary vertices are adjacent, the second and fourth boundary vertices are not adjacent."))), DescribeRole.Theorem))));
}
