using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class ThresholdDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "The broom, double star and three-one-one spider have exact host threshold fifteen.",
            "evidence-not-specified-by-formal-manifest"),
        H("Exact thresholds for three six-vertex trees"),
        Blocks(
            Node("three-tree-host-sixteen-claim", "An exact host of order sixteen", "claim", DescribeRole.Definition,
                "The claim asks for a graph on sixteen vertices exact for at least one of the broom, double star and spider with legs of lengths three, one and one."),
            Node("three-tree-host-sixteen-excluded", "Exclusion at order sixteen", "result", DescribeRole.Theorem,
                "If every component has at most five vertices, two successive pairs can be chosen while leaving at least six vertices separated from both pairs. That residue contains a nonadjacent pair, so the six selected vertices fit within two disjoint edges and two isolates. Otherwise take a component with at least six vertices. Its vertices cannot form a clique and it contains a triple that fits in a three-vertex path. When the exterior meets two or more components, three exterior vertices fit within an edge and an isolate. The connected bound forces this case for the spider. The double star also admits two disjoint three-vertex paths when the exterior is a single component. For the broom, a component on at least seven vertices supplies an independent triple and a fourth vertex. Together with two exterior vertices they fit within a claw and an edge. Each resulting graph is a proper spanning subgraph of the respective tree."),
            Node("three-tree-exact-threshold", "Exact value fifteen", "exact_threshold", DescribeRole.Theorem,
                "Three disjoint cliques of order five give an exact host for each pattern. Every larger finite host has an induced restriction of order sixteen, and the exactness condition passes to that restriction. Thus the broom, double star and spider each have exact threshold fifteen in Question 1 of Caro, Tuza and Zarb.",
                AssessedProvenance.FromRepo(Source))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
