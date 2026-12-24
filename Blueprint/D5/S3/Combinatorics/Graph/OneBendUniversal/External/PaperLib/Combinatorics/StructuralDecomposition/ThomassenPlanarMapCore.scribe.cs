using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition;

internal sealed class ThomassenPlanarMapCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/ThomassenPlanarMapCore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    private static readonly LibraryNoteRef TauCetiSource = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A planar map consists of a rotation permutation on actual graph darts. It preserves the first vertex, and two darts with the same first vertex lie in one rotation cycle. Let o denote orbit count and alpha dart reversal. The signed integer equality o(rot) + o(alpha) + o(alpha times rot) = card(darts) + 2 holds. Facial succession is rotation after reversal.",
        H("Combinatorial planar maps"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "PlanarMap"),
                H("Combinatorial planar maps"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A planar map consists of a rotation permutation on actual graph darts. It preserves the first vertex, and two darts with the same first vertex lie in one rotation cycle. Let o denote orbit count and alpha dart reversal. The signed integer equality o(rot) + o(alpha) + o(alpha times rot) = card(darts) + 2 holds. Facial succession is rotation after reversal."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("source-arrow-walk"),
                DeclarationHandle.Create(Prefix + "reachable_induce_iff"),
                H("Reachability within an induced graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(TauCetiSource),
                Blocks(Paragraph(Text("Two vertices of an induced subgraph are reachable exactly when a walk between them in the original graph has its entire support within the vertex subset."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("source-vertex-connectivity"),
                DeclarationHandle.Create(Prefix + "isVertexConnected_iff"),
                H("Vertex connectivity by deleting small subsets"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(TauCetiSource),
                Blocks(Paragraph(Text("A graph is k-vertex-connected exactly when its vertex cardinality is at least k plus one and deletion of any subset of extended cardinality less than k leaves a preconnected induced graph."))), DescribeRole.Theorem))));
}
