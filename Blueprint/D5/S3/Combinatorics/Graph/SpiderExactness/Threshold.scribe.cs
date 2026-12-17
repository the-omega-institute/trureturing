using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpiderExactness;

internal sealed class SpiderExactThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/SpiderExactness/Threshold";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "The six-vertex spider with legs of lengths 2, 2 and 1 has exact host threshold eleven.",
            "evidence-not-specified-by-formal-manifest"),
        H("The exact host threshold for the six-vertex spider"),
        Blocks(
            Node("spider-pattern", "The six-vertex spider", "T", DescribeRole.Definition,
                "The graph on vertices 0 through 5 has edges 01, 12, 03, 34 and 05."),
            Node("spider-exact-host", "Exact hosts", "Exact", DescribeRole.Definition,
                "For every embedding of the six labeled vertices into the host, the pullback avoids strict graph inclusion with the spider in both directions. Testing every labeling makes this equivalent to requiring each induced six-vertex graph to be isomorphic to the spider or incomparable with it under spanning containment. The Lean condition is vacuous below order six. Such orders are below the attained maximum.",
                AssessedProvenance.FromLiterature(Source)),
            Node("spider-twelve-claim", "A twelve-vertex exact host", "claim", DescribeRole.Definition,
                "The claim asserts that some simple graph on Fin 12 is exact for the spider."),
            Describe.Lean(
                DescribeId.Create("spider-exact-twelve"), DeclarationHandle.Create(Module + ".result"),
                H("Exclusion at order twelve"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The finite enumeration yields 22 connected exact representatives on six vertices. " +
                        "Each has an induced four-vertex graph that fits as a spanning subgraph of the path P4. " +
                        "The check tests 1,524 attachments at order eight and yields zero connected exact representatives.")),
                    Paragraph(Text(
                        "Exactness passes to induced subgraphs. A component with at least eight vertices supplies " +
                        "a connected induced eight-vertex graph by growing a connected set one vertex at a time. " +
                        "A component of size six or seven supplies a connected induced six-vertex graph and thus " +
                        "four vertices whose induced graph fits within P4. Together with any two vertices outside " +
                        "the component, they give a strict spanning subgraph of the spider. The path fits on " +
                        "vertices 2, 1, 0 and 5, and the two outside vertices fit on 3 and 4.")),
                    Paragraph(Text(
                        "If all components have at most five vertices, select six vertices with at most two per component. " +
                        "If taking up to two vertices from each component yielded at most five, the host could have " +
                        "at most eleven vertices in total, attained by two components of size five and a singleton. " +
                        "The selected graph is a matching with isolates. It fits strictly within the spider using " +
                        "the perfect matching 05, 12 and 34. These cases rule out an exact host on twelve vertices."))),
                DescribeRole.Theorem),
            Node("spider-exact-threshold", "Exact value eleven", "exact_threshold", DescribeRole.Theorem,
                "Two disjoint cliques of size five and one isolated vertex give an exact host of order eleven. Each induced six-vertex graph is disconnected and contains a triangle, so neither spanning containment direction holds. Every host of order at least twelve has an induced restriction on twelve vertices, which would inherit exactness. This settles the case of the spider with legs of lengths 2, 2 and 1 in Question 1 of Caro, Tuza and Zarb. For each tree, the question asks for its exact threshold or a proof of the stated interval.",
                AssessedProvenance.FromRepo(Source))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
