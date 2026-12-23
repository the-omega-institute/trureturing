using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class WagnerPlanarMapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/WagnerPlanarMap.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every dart of a finite two-connected planar map lies on a face with an integer period m at least three. The m successive darts are distinct, their first vertices are distinct, successive boundary vertices are adjacent, and precisely these darts constitute the facial orbit.",
        H("A simple facial boundary enumeration"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "exists_faceCycle_enum"),
                H("A simple facial boundary enumeration"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every dart of a finite two-connected planar map lies on a face with an integer period m at least three. The m successive darts are distinct, their first vertices are distinct, successive boundary vertices are adjacent, and precisely these darts constitute the facial orbit."))), DescribeRole.Theorem))));
}
