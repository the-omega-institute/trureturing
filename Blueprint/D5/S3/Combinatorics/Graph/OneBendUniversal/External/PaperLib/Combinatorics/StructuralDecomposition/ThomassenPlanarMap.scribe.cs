using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class ThomassenPlanarMapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMap.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    private static readonly LibraryNoteRef TauCetiSource = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite two-connected planar map gives a planar map on the induced graph with one vertex removed. Its rotation skips the deleted darts and the resulting Euler equation follows from the vertex deletion identities.",
        H("Deleting a vertex of a two-connected map"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "deleteVertex"),
                H("Deleting a vertex of a two-connected map"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A finite two-connected planar map gives a planar map on the induced graph with one vertex removed. Its rotation skips the deleted darts and the resulting Euler equation follows from the vertex deletion identities."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("source-dart"),
                DeclarationHandle.Create(Prefix + "dartFstEquivNeighborSet"),
                H("Outgoing darts and neighbors"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(TauCetiSource),
                Blocks(Paragraph(Text("The darts having a specified first vertex are equivalent to its neighbor set. Map a dart to its second vertex and reconstruct the unique dart from the corresponding neighbor."))), DescribeRole.Definition))));
}
