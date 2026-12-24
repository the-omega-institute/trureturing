using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class NearTriangulationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/NearTriangulation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Given a finite two-vertex-connected simple graph with a planar map and a specified dart, there is a two-connected simple supergraph with a planar map, the same outer dart endpoints and the same outer vertex set, such that every nonouter face has length three.",
        H("Triangulating the interior of a planar map"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "exists_nearTriangulation"),
                H("Triangulating the interior of a planar map"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Given a finite two-vertex-connected simple graph with a planar map and a specified dart, there is a two-connected simple supergraph with a planar map, the same outer dart endpoints and the same outer vertex set, such that every nonouter face has length three."))), DescribeRole.Theorem))));
}
