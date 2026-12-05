using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class FourCliqueCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/clowzaguia2025copnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exceptional fraction of distinct labeled graphs admitting a partition into at most four cliques tends to zero.",
        H("Counting distinct labeled four-clique graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-clique-class"),
                DeclarationHandle.Create(Prefix + "FourClique"),
                H("The counted class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The vertices are the fixed labels Fin n. A graph belongs to the class if some assignment of the labels to four parts makes each part a clique. Empty parts are allowed. Each edge set contributes once, even if it admits several such assignments."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("four-clique-exception"),
                DeclarationHandle.Create(Prefix + "FourCopException"),
                H("The two bad events"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The graph is disconnected, or a team of fewer than four cops can force capture in the finite-horizon game."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("four-clique-typical"),
                DeclarationHandle.Create(Prefix + "typical_four"),
                H("The exceptional fraction tends to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every order n, divide the number of graphs in the counted class satisfying either bad event by the number of graphs in that class. The real ratio tends to zero as n tends to infinity through the naturals.")),
                    Paragraph(Text("For a prescribed partition, cross edges are Boolean choices. A candidate robber destination uses at most four bits, and distinct destinations give disjoint blocks of bits. A union bound over probes now bounds the bad pairs with balanced parts. A balanced reference assignment and the cross-edge count bound the contribution of unbalanced assignments.")),
                    Paragraph(Text("An anchor certificate requires every vertex outside the chosen anchors to have a nonneighbor among the twenty anchors in every other part. The certificate holds for a fraction at least (1023/1024) to the power n on each balanced assignment. A certified graph and its eighty ordered anchors recover the assignment, so there are at most n to the power eighty certificates per graph under the chosen anchor rule. This gives the distinct-graph denominator needed to retain exponential decay.")),
                    Paragraph(Text("Each independent set has at most one vertex per part, so a graph in the class won by fewer cops than its independence number lies in the exceptional set. Applying the limit to all labeled graphs avoiding an induced nine-cycle additionally requires the Balogh–Butterfield estimate for the fraction outside the four-clique class."))),
                DescribeRole.Theorem)),
        []));
}
