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
                Blocks(Paragraph(Text("Journal Conjecture 79 and arXiv v2 Conjecture 9.6 both take n ≥ 1, so the star has L = n + 1 ≥ 2 vertices. Journal Proposition 80 and arXiv v2 Proposition 9.7 assume n ≥ k₁ and n ≥ k₂ for the two side sizes of a connected bipartite graph. For each finite simple graph G and each star on L ≥ 2 vertices, all rational power-sum coefficients of the involution of its H-chromatic symmetric function are nonnegative, or all are nonpositive. One weak sign works for every partition of N = |V(G)| for the fixed pair (G, L). Sum over homomorphisms and bijective target labelings in L variables. Lift the ordinary monomial coefficients, with zero for partitions of length greater than L, and recover the unique rational power-sum expansion in N variables. The involution multiplies the coefficient of a partition with m parts by (−1)^(N−m)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("eagles-et-al-2022-star-p-monotonicity"), ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("edge-star-corrected"),
                DeclarationHandle.Create(Owner + ".edge_star_corrected"),
                H("Common sign for bipartite sources with an edge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles, LinPierson),
                Blocks(Paragraph(Text("Choose the smaller vertex side in each connected bipartite component, including the empty side at each isolate, and let r be their total size. The sign correction is (−1)^max(r−1,N−L). For L ≤ N−r, a nonsingleton block away from the center supplies the Stirling cancellation. When all blocks away from the center are singletons, the binomially bounded alternating Stirling sum controls the remaining contribution. For L ≥ N−r+1, all terms of the componentwise expansion survive the monomial length cutoff, giving the large-star sign from Lin and Pierson. At L = N−r+1, the exponents r−1 and N−L agree."))),
                DescribeRole.Theorem))));
}
