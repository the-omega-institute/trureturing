using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class PlanarMapSplitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/PlanarMapSplit.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let a finite two-connected graph have two vertex subsets intersecting in exactly two adjacent vertices, with every graph edge entirely in one subset. If the first subset has at least three vertices, its induced graph is two-connected.",
        H("Connectivity of one side of an adjacent two-cut"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "isVertexConnected_two_of_two_cut"),
                H("Connectivity of one side of an adjacent two-cut"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Let a finite two-connected graph have two vertex subsets intersecting in exactly two adjacent vertices, with every graph edge entirely in one subset. If the first subset has at least three vertices, its induced graph is two-connected."))), DescribeRole.Theorem))));
}
