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
                    Paragraph(Text("For a prescribed assignment, cross edges are Boolean choices. Fix a probe consisting of that assignment, a robber vertex, a placement of fewer than four cops, and a target part unoccupied by the cops. A candidate destination is a vertex of the target part distinct from the robber vertex. It tests at most four cross-edge bits, one for each distinct cop or robber vertex outside that part. Within this probe, distinct destinations give disjoint blocks of bits. The same edge can be tested in several probes. A union bound over probes bounds extension failure on balanced assignments. A balanced reference assignment and the cross-edge count bound the contribution of unbalanced assignments.")),
                    Paragraph(Text("An assignment is balanced when every part has at least the integer quotient of n by eight vertices. For n at least 1024, choose twenty distinct anchors in each part of every balanced assignment. The certificate requires every nonanchor vertex to have a nonneighbor among the twenty anchors in each other part. For each such assignment, at least a fraction (1023/1024) to the power n of its cross-edge choices satisfy the certificate. A certified graph and its eighty ordered anchors recover the assignment and its cross-edge choices, so there are at most n to the power eighty certified pairs per graph under the chosen anchor rule. This gives the distinct-graph denominator needed to retain exponential decay.")),
                    Paragraph(Text("Every independent set has at most four vertices, one per clique at most, so a graph in the class won by fewer cops than its independence number lies in the exceptional set. Every graph in the class avoids an induced nine-cycle because a clique can contain at most two vertices of such a cycle. Transfer to all labeled graphs avoiding an induced nine-cycle additionally needs the Balogh–Butterfield estimate that the fraction outside the four-clique class tends to zero. That estimate and the transfer remain external to this Lean result."))),
                DescribeRole.Theorem)),
        []));
}
