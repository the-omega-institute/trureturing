using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic;

internal sealed class EaglesStarDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");
    private static readonly LibraryNoteRef LinPierson = LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eagles et al. Conjecture 79 holds for every finite simple graph and every nontrivial star target.",
        H("Power-sum monotonicity for every finite star target"),
        Blocks(
            Describe.Lean(DescribeId.Create("eagles-conjecture79"),
                DeclarationHandle.Create(Owner + ".eagles_conjecture79"),
                H("Eagles et al., Conjecture 79"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles, LinPierson),
                Blocks(Paragraph(Text("For each finite simple graph G and each star on L ≥ 2 vertices, all rational power-sum coefficients of the involution of its H-chromatic symmetric function are nonnegative, or all are nonpositive. The sign is common to the partitions of the vertex count. The coefficient of p indexed by a partition with m parts is multiplied by (−1)^(N−m) under the involution."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-star-corrected"),
                DeclarationHandle.Create(Owner + ".edge_star_corrected"),
                H("Common sign for bipartite sources with an edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles, LinPierson),
                Blocks(Paragraph(Text("Choose the smaller vertex side in each connected bipartite component, including the empty side at each isolate, and let r be their total size. The sign correction is (−1)^max(r−1,N−L). The hook bound and ordinary-block cancellation agree at L = N−r+1. The formal argument follows the written resolution in PR #37518, using the alternating Stirling bound for smaller stars and the componentwise calculation for larger stars."))),
                DescribeRole.Theorem))));
}
