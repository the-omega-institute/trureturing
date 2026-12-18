using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityTwoCenterMatchingDocument : IScribeDocumentDefinition
{
    private const string MatchingStatement =
        "For every pair of natural numbers n and k with n ≥ 100 and " +
        "2n − 9 ≤ k ≤ 2n − 13 + ⌊(n − 2)/2⌋, the greatest cardinality of a " +
        "MutualShortest selection in K(n, 2) is (n choose 2) − (k + 10). The value is attained.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        MatchingStatement,
        H("Exact mutual Kneser visibility on the two-center matching interval"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-two-center-matching-mutual-exact"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityTwoCenterMatching.mutual_two_center_matching_exact"),
                H("Mutual maximum with a matching on the leaves"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(MatchingStatement)),
                    Paragraph(Text("This interval of Cicerone's Problem 1 uses ground pairs as vertices of K(n, 2), with adjacency given by disjointness. For every distinct nonadjacent pair of selected vertices, MutualShortest requires k + 1 internally vertex-disjoint shortest paths in the original graph whose internal vertices all lie outside the selection.")),
                    Paragraph(Text("Omit all pairs incident to either of two centers, including their common pair. Also omit a matching of k + 13 − 2n pairs on the n − 2 remaining points. An active triple spans at most one omitted pair, so it avoids both centers. It meets at most nine omitted pairs and leaves at least k + 1 omitted pairs disjoint from it.")),
                    Paragraph(Text("Deleting a universal vertex preserves adjacency inside each surviving triple and reduces each of its three vertex degrees by one. The degree sum counts internal edges twice, so subtracting the internal edge count gives the number of edges touching the triple. It falls by exactly three, which lowers the cap on active triples by three.")),
                    Paragraph(Text("A larger feasible selection could be thinned to k + 9 omissions. Every active triple would then meet at most eight omitted edges. If every vertex lies in an active triple, degree counting gives an active triple meeting at least nine edges. Removing a universal center lowers the cap to five, and the dense residual graph must have a second universal center. If the graph has no universal vertex and some vertex lies in no active triple, that vertex and a nonneighbor are adjacent to all the other vertices. Adding their common edge gives two universal centers and preserves the cap on active leaf triples.")),
                    Paragraph(Text("After removing two universal centers, the residual graph has between three and ⌊(n − 2)/2⌋ edges and active-triple cap two. The residual edge count puts every vertex in an active triple and bounds all degrees by two. A degree-two vertex forces an isolated vertex by the degree sum, and those two vertices together with an endpoint of an edge away from the degree-two vertex meet at least three edges in an active triple. With maximum degree one, take one endpoint of each of three different matching edges. This rules out cap two through the upper endpoint."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-two-center-matching-mutual"),
                    ResolutionKind.Proved)))));
}
