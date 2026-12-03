using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class SpinalWeightedFiedlerRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/pinedaetal2026spinalfiedler");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positively weighted spinal tree can have Fiedler extrema at a distance below its diameter.",
        H("Fiedler extrema on weighted spinal trees"),
        Blocks(
            Node("spine", "Spine", "IsSpine",
                "A spine is a simple path of diameter length through every vertex of degree at least three. Path length, distance and diameter count edges of the underlying tree.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("pendant", "Constant weights along pendant paths", "ConstantPendantWeights",
                "Fix a spine. Every simple path that starts on the spine and stays off it after its first vertex must have equal weights on all its edges. In a spinal tree these paths are precisely the initial portions of the attached pendant paths, including each full path.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("claim", "The constant-pendant-path extension in Question 9.1", "claim",
                "For every finite tree with at least two vertices and positive edge weights, suppose some spine has constant weights along each attached pendant path. For every nonzero real eigenvector of the weighted combinatorial Laplacian at its second eigenvalue, every global maximum and every global minimum must be at a distance equal to the graph diameter. The Laplacian uses weighted degrees on the diagonal and the negatives of the edge weights off the diagonal, with the usual counting measure on vertices.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "A five-vertex refutation", "result",
                "The edges 01, 12, 03 and 04 have weights 4, 4, 1 and 1, respectively. The path 2–1–0–3 has diameter length three and contains the sole branching vertex. Its only attached pendant path is the edge 04. The weighted Laplacian sends (0, 0, 0, 1, −1) to itself. On a vector with zero coordinate sum, 56 times the Laplacian energy minus 56 times the squared norm is a sum of three squares with positive coefficients. This proves that the smallest Rayleigh quotient on the zero-sum subspace is one. The unique maximum and minimum occur at vertices 3 and 4, at distance two. Since the witness also has a spine and arbitrary positive weights are allowed in the first version of Question 9.1, it refutes that version as well.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("wsf-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))),
            role);
}
