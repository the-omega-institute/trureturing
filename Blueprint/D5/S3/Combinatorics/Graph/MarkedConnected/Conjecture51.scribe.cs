using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MarkedConnected;

internal sealed class Conjecture51Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/alghafridossouolory2026connectedsets");
    private static readonly LibraryNoteRef Numbering =
        LibraryNoteRef.Create("D5/L/Combinatorics/eventarjan1976stnumbering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected induced sets containing every mark satisfy the triangular gap lower bound.",
        H("Alghafri–Dossou-Olory Conjecture 51"),
        Blocks(
            Node("marked-count", "Count of connected marked supersets", "markedCount",
                "On a finite vertex type, count the finite vertex subsets A for which S is a subset of A and the simple graph induced by G on A is connected. Connectivity includes nonemptiness.", DescribeRole.Definition),
            Node("gap-minimum", "Minimum triangular cost", "gapMinimum",
                "For natural numbers ell and m, take the infimum in the naturals of the costs of all functions g from Fin ell to the naturals whose sum equals m. The cost is the sum of binomial coefficients choose(g(i)+1,2). For positive ell this is the minimum over a nonempty set of costs and agrees with the triangular gap cost in Section 8.3.", DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("order-bound"), DeclarationHandle.Create(Prefix + "markedCount_of_stOrder"),
                H("The marked-set bound from an st-order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Numbering),
                Blocks(Paragraph(Text("Let V be finite and G a connected simple graph. Let s,t and r form an st-order on the full vertex set. For every finite set S containing s, the marked count is at least one plus gapMinimum applied to the cardinality of S and the number of unmarked vertices. Assign each unmarked vertex to its most recent marked predecessor. The gap sizes sum to the number of unmarked vertices. For each unordered pair of vertices in a gap, allowing equal endpoints, delete the closed rank interval between them. The prefix stays connected to s and any surviving suffix stays connected to t. The edge st joins the two surviving pieces. No mark is deleted. Distinct endpoint pairs give distinct complements, and the full vertex set supplies one additional connected set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conjecture"), DeclarationHandle.Create(Prefix + "conjecture51"),
                H("Conjecture 51"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Numbering),
                Blocks(Paragraph(Text("For every finite simple graph G with at least three vertices, assume G is connected and every graph obtained by deleting one vertex is connected. For every nonempty finite marked subset S, markedCount G S is at least 1 + gapMinimum(|S|, |V| - |S|). Choose a marked vertex s and a neighbor t, use the st-order existence theorem for that edge, and apply the marked-set bound. This gives the asserted inequality for every 2-connected graph in the stated class."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string title, string name, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role);
}
