using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.SimpleGraph.Connectivity;

internal sealed class VertexConnectivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexConnectivity.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A graph is k-vertex-connected exactly when its vertex cardinality is at least k plus one and deletion of any subset of extended cardinality less than k leaves a preconnected induced graph.",
        H("Vertex connectivity by deleting small subsets"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "isVertexConnected_iff"),
                H("Vertex connectivity by deleting small subsets"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A graph is k-vertex-connected exactly when its vertex cardinality is at least k plus one and deletion of any subset of extended cardinality less than k leaves a preconnected induced graph."))), DescribeRole.Theorem))));
}
