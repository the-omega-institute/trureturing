using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence;

internal sealed class PolygonalWindingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/PolygonalWinding.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a polygonal loop, suppose a specified edge has distinct endpoints and its midpoint is on no other edge. A sufficiently small positive displacement perpendicular to the edge, in the two opposite directions from its midpoint, gives points outside the polygonal locus with different polygonal winding values.",
        H("Different winding values across an edge"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "exists_pos_polygonalWinding_ne_across_edge"),
                H("Different winding values across an edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a polygonal loop, suppose a specified edge has distinct endpoints and its midpoint is on no other edge. A sufficiently small positive displacement perpendicular to the edge, in the two opposite directions from its midpoint, gives points outside the polygonal locus with different polygonal winding values."))), DescribeRole.Theorem))));
}
