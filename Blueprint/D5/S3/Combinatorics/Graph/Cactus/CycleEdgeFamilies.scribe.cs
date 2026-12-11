using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class CycleEdgeFamiliesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A simple cycle contributes its edge set once, regardless of its starting point and direction. A one-vertex separation gives a disjoint partition of these edge sets.",
        H("Simple cycle edge sets"),
        Blocks(
            Describe.Lean(DescribeId.Create("cactus-cycle-support-at-cut"),
                DeclarationHandle.Create(Prefix + "cycle_support_at_cut"), H("A cycle stays on one side"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If all vertices of a simple cycle belong to the union of the cut pieces, its support lies entirely on one side. Crossing from one side to the other and back would repeat the cut vertex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-cycle-edges-at-cut"),
                DeclarationHandle.Create(Prefix + "cycle_edges_at_cut"), H("Realization of a cycle on a side"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose OneCut G a L R and let w be a simple closed walk in G whose support lies in L ∪ R. There is a side U equal to L or R, a vertex v of U, and a simple closed walk from v to v in G induced on U. Mapping its ordered edge list to ambient edges by the subtype inclusion gives the edge list of w."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-cycles"),
                DeclarationHandle.Create(Prefix + "cycles"), H("Cycle edge sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This family consists of the edge sets of closed walks that are simple cycles."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-cycles-of-length"),
                DeclarationHandle.Create(Prefix + "cyclesOfLength"), H("Cycle edge sets of prescribed length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select the cycle edge sets of cardinality k. For a simple cycle its walk length equals the number of distinct edges."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-edge-cactus"),
                DeclarationHandle.Create(Prefix + "EdgeCactus"), H("The edge-set cactus condition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct simple-cycle edge sets are edge-disjoint."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-cycle-count-iso"),
                DeclarationHandle.Create(Prefix + "cycle_count_iso"), H("Cycle counts under isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Image under a graph isomorphism bijects the cycle edge sets of each prescribed cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-cycle-count-at-cut"),
                DeclarationHandle.Create(Prefix + "cycle_count_at_cut"), H("Cycle counts add across a cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite carrier covered by the pieces, the count at each length is the sum of the induced-side counts. The image families are disjoint since any shared edge would require two vertices in the intersection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-edge-cactus-at-cut"),
                DeclarationHandle.Create(Prefix + "edgeCactus_at_cut"), H("The cactus condition at a cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the pieces cover the carrier, the ambient graph is an edge-set cactus exactly when both induced pieces are."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-edge-cactus-iso"),
                DeclarationHandle.Create(Prefix + "edgeCactus_iso"), H("The cactus condition under isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A graph isomorphism preserves and reflects disjointness of the cycle edge sets."))), DescribeRole.Theorem)),
        []));
}
