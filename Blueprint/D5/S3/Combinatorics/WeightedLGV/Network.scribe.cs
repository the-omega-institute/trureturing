using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class NetworkDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Network.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A ranked weighted quiver supplies arbitrary source and sink maps and arbitrary edge weights. Complete vertex sets include both endpoints. No endpoint injectivity, nonzero-weight, positivity or nontrivial-ring assumption is imposed.",
        H("Signed Weighted LGV: Network"),
        Blocks(
            Node("weighted-lgv-network-rankedquivernetwork", "RankedQuiverNetwork", "RankedQuiverNetwork", "A finite weighted quiver whose arrows strictly decrease a natural-valued rank, with designated sources and sinks.", DescribeRole.Definition),
            Node("weighted-lgv-network-tofinitepathnetwork", "toFinitePathNetwork", "toFinitePathNetwork", "Forget the quiver presentation and retain the finite path-network data.", DescribeRole.Definition),
            Node("weighted-lgv-network-tofinitepathnetwork-weight", "toFinitePathNetwork weight", "toFinitePathNetwork_weight", "Source-equivalent theorem toFinitePathNetwork_weight, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-network-pathmatrix", "pathMatrix", "pathMatrix", "The weighted path matrix of a ranked quiver network.", DescribeRole.Definition),
            Node("weighted-lgv-network-vertexfinset", "vertexFinset", "vertexFinset", "The finite set of vertices visited by a quiver path, including endpoints.", DescribeRole.Definition),
            Node("weighted-lgv-network-mem-vertexfinset", "mem vertexFinset", "mem_vertexFinset", "Source-equivalent theorem mem_vertexFinset, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-network-vertexdisjoint", "VertexDisjoint", "VertexDisjoint", "Two paths are vertex-disjoint when their complete vertex sets are disjoint.", DescribeRole.Definition),
            Node("weighted-lgv-network-not-vertexdisjoint-iff", "not vertexDisjoint iff", "not_vertexDisjoint_iff", "Source-equivalent theorem not_vertexDisjoint_iff, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Theorem),
            Node("weighted-lgv-network-signedvertexdisjoint", "SignedVertexDisjoint", "SignedVertexDisjoint", "Pairwise vertex-disjointness, expressed through the abstract ordered LGV API.", DescribeRole.Definition),
            Node("weighted-lgv-network-instdecidablepredsignedvertexdisjoint", "instDecidablePredSignedVertexDisjoint", "instDecidablePredSignedVertexDisjoint", "Source-equivalent instance instDecidablePredSignedVertexDisjoint, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Definition),
            Node("weighted-lgv-network-weight-comp-mul-weight-comp-eq-swap", "weight comp mul weight comp eq swap", "weight_comp_mul_weight_comp_eq_swap", "Swapping the two tails of paths meeting at x preserves their combined multiplicative weight.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
