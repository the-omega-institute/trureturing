using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every natural k ≥ 60 at order n = k + 5, the attained mutual and outer fault-visibility maxima in K(n, 2) are (n choose 2) − k − 4 and (n choose 2) − k − 9, respectively.",
        H("Kneser visibility maxima at order k + 5"),
        Blocks(
            Paragraph(Text("For k ≥ 60 and n = k + 5, we have 7 ≤ n ≤ 2k + 5 and k + 1 < (n − 3 choose 2). This order gives a slice of Problem 1 in Cicerone's arXiv v1 paper. In K(n, 2), vertices are two-element subsets of an n-element ground set and adjacency is disjointness. Two distinct nonadjacent vertices form a ground triple by union. The internal vertex of each original shortest path is a ground pair disjoint from the triple. Such a path avoids the selection internally exactly when that ground pair is omitted.")),
            Describe.Lean(DescribeId.Create("kneser-plus-five-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_five_exact"),
                H("Exact mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k ≥ 60 at n = k + 5, the maximum attained under MutualShortest is (n choose 2) − k − 4. Each distinct nonadjacent pair of selected vertices requires k + 1 internally disjoint shortest paths in the original graph with internal vertices outside the selection.")),
                    Paragraph(Text("A triple is active for mutual visibility when it contains at least two selected pairs. Thin a putative larger selection to exactly k + 3 = n − 2 omissions. An active triple can meet at most two omitted edges. Every ground vertex lies in an active triple, so the omitted degrees are at most two. The degree sum is 2(n − 2), forcing at least n − 4 vertices of degree two. Choose three of them pairwise nonadjacent in the omitted graph. Their triple is active and meets six omitted edges.")),
                    Paragraph(Text("Cicerone's Proposition 6.7(i) with clique size n − 1 gives the attaining family, the complement of the full omitted star. The difference of binomial coefficients in that proposition is n − 4 = k + 1. A triple containing the center has only one selected pair. An active triple consists of three leaves and leaves exactly k + 1 omitted pairs disjoint from it. The matching upper bound establishes optimality on this slice."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-five-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-plus-five-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_five_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k ≥ 60 at n = k + 5, the maximum attained under OuterShortest is (n choose 2) − k − 9. Each distinct nonadjacent pair with at least one selected endpoint requires k + 1 internally disjoint shortest paths in the original graph with internal vertices outside the selection.")),
                    Paragraph(Text("An outer-active triple contains at least one selected pair. Thin a putative larger selection to exactly k + 8 = n + 3 omissions. Each active triple can meet at most seven omissions. For each ground vertex there is a selected pair among the other vertices, since (n − 1 choose 2) exceeds n + 3. That pair gives an active triple through the vertex, so every omitted degree is at most seven.")),
                    Paragraph(Text("The degree sum forces at least twelve vertices of degree at least two. For any ground vertex v, choose one of those vertices outside its closed neighborhood and a third vertex outside both closed neighborhoods. The resulting independent triple is active and meets at least d(v) + 2 omitted edges, so d(v) ≤ 5. Counting again gives at least eighteen vertices of degree at least two. Both added vertices can now be chosen from that set by the same rule, giving at least d(v) + 4 touched omissions and hence d(v) ≤ 3.")),
                    Paragraph(Text("The degree sum now forces at least six vertices of degree three. Choose one of them, then choose two more degree-three vertices outside its closed neighborhood. The triple has at most one internal edge, is active, and touches at least eight omitted edges, a contradiction.")),
                    Paragraph(Text("For attainment, omit the edges of two disjoint four-vertex cliques and a cycle on the remaining n − 8 ground vertices. There are 6 + 6 + (n − 8) = k + 9 omissions. A triple containing a cycle vertex has degree sum at most eight. A triple wholly on clique vertices contains two in the same clique, so at least one internal edge is counted twice in the degree sum of nine. Every triple therefore meets at most eight omissions, leaving at least k + 1 disjoint omissions. The upper bound and this construction give the exact outer value on the stated slice."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-five-outer"),
                    ResolutionKind.Proved)))));
}
