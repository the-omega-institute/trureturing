using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class LeeThresholdDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/LeeThreshold.";
    private static readonly LibraryNoteRef Lee =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lee2026stardecomposition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp threshold in Lee’s Question 6(i).", H("The sharp threshold in Lee’s Question 6(i)"), Blocks(
            Describe.Lean(DescribeId.Create("star-lee-threshold-1"),
                DeclarationHandle.Create(Prefix + "LeeQuestion6i"),
                H("Exact scope of Question 6(i)"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Lee),
                Blocks(Paragraph(Text("For every finite simple complete multipartite graph G and every integer k at least four, if d(u)+d(v) is at least k squared for every edge uv, then the edges of G partition into stars with k or k+1 leaves. Edgeless graphs satisfy the edge condition and have the empty decomposition."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("star-lee-threshold-2"),
                DeclarationHandle.Create(Prefix + "leeQuestion6i"),
                H("The threshold k squared suffices"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Lee),
                Blocks(Paragraph(Text("The proof uses strong induction on the order. The edgeless and bipartite cases have direct decompositions. For graphs with at least three parts, the large-part construction precedes the order bound at k equal to four. For k at least five, high minimum degree gives the rounding case. Low minimum degree then leaves either a checked bounded domain at k at most eight or the cyclic construction at k at least nine."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lee-2026-multipartite-star-decomposition"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("star-lee-threshold-3"),
                DeclarationHandle.Create(Prefix + "sharpness_tripartite"),
                H("Lee’s tripartite sharpness example"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Lee),
                Blocks(Paragraph(Text("For each k at least three, the complete tripartite graph with part sizes k(k-1)-1, k-2 and 1 has every adjacent degree-sum at least k squared minus one, with equality on an edge between the first two parts. In any eligible orientation every edge incident to the largest part must point into that part. To avoid a forbidden score, each vertex of the middle part must point to the singleton. The singleton is then forced to have the same forbidden score k(k-1)-1. This is Proposition 4.6 of Lee’s paper."))),
                DescribeRole.Theorem))));
}
