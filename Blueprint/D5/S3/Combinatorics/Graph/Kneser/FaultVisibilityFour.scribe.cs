using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFour.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every natural k ≥ 60 at n = k + 4, the attained mutual and outer fault-visibility maxima in K(n, 2) are (n choose 2) − k − 7 and (n choose 2) − k − 10, respectively.",
        H("Kneser visibility maxima at order k + 4"),
        Blocks(
            Paragraph(Text("At n = k + 4 and k ≥ 60, we have 7 ≤ n ≤ 2k + 5 and k + 1 < (n − 3 choose 2). This is a slice of Problem 1 in Cicerone's arXiv v1 paper. Vertices of K(n, 2) are ground pairs, adjacent when disjoint. Two distinct nonadjacent vertices have a ground triple as their union. Their original shortest paths have length two. Each ground pair disjoint from the triple gives a different internal vertex, and the path avoids the selection internally exactly when that pair is omitted.")),
            Describe.Lean(DescribeId.Create("kneser-plus-four-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_four_exact"),
                H("Exact mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k ≥ 60 and n = k + 4, the greatest attainable cardinality under MutualShortest is (n choose 2) − k − 7. Every distinct nonadjacent pair of selected vertices needs k + 1 internally disjoint original shortest paths with internal vertices outside the selection.")),
                    Paragraph(Text("A mutual-active triple contains at least two selected pairs. By downward closure, thin a putative larger selection to k + 6 = n + 2 omissions. An active triple can touch at most five omitted edges. In the omitted graph, a vertex of degree at least six with two nonneighbors gives an active triple with them. A vertex of degree n − 2 has a unique nonneighbor, whose incident omitted edges are among the four edges off the center. Extend their pair by a third vertex nonadjacent to that nonneighbor to get an active triple. In both cases the triple touches at least six omissions.")),
                    Paragraph(Text("A universal center accounts for n − 1 edges, leaving exactly three distinct simple edges on n − 1 ≥ 6 leaves. If the three edges are disjoint, choose one endpoint of each. If two share an endpoint, choose that endpoint, a different endpoint of the third edge, and a leaf outside all their endpoints. The three chosen leaves cover all the residual edges and span at most one of them. Their active triple touches all three residual edges and three star edges. If every omitted degree is at most five, the degree sum 2(n + 2) forces at least seventeen vertices of degree at least two. Three pairwise nonadjacent vertices from that set form an active triple touching at least six omissions.")),
                    Paragraph(Text("For attainment, omit a full star and a four-edge matching on its leaves. There are n + 3 = k + 7 omissions. Any active triple avoids the center, since a triple through it contains two omitted star edges. Each leaf has omitted degree at most two, so an active triple touches at most six omissions and leaves at least k + 1 disjoint from it."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-four-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-plus-four-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_four_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k ≥ 60 and n = k + 4, the greatest attainable cardinality under OuterShortest is (n choose 2) − k − 10. Every distinct nonadjacent pair with at least one selected endpoint needs k + 1 internally disjoint original shortest paths with internal vertices outside the selection.")),
                    Paragraph(Text("An outer-active triple contains at least one selected pair. By downward closure, thin a putative larger selection to k + 9 = n + 5 omissions. An active triple can touch at most eight omissions. Since (n − 1 choose 2) > n + 5, each vertex lies in an active triple formed with a selected pair avoiding that vertex, giving omitted degree at most eight.")),
                    Paragraph(Text("The degree sum 2(n + 5) now gives at least eleven vertices of degree at least two. For any vertex, choose one of these outside its closed neighborhood, then a third vertex outside both closed neighborhoods. The independent triple uses at least two incidences in addition to the original vertex's degree, reducing that degree to at most six. Recounting gives at least fifteen vertices of degree at least two. The union of two closed neighborhoods has size at most fourteen, so both extra vertices can have degree at least two. Their independent triple reduces the degree cap to four.")),
                    Paragraph(Text("At cap four there are at least twenty-five vertices of degree at least two. A degree-four vertex must neighbor every other vertex of degree at least three. Otherwise, extend the nonedge to an independent triple with a third vertex of degree at least two outside both closed neighborhoods. It touches at least nine omissions. The degree sum forces at least five vertices of degree at least three, and they all lie in the closed neighborhood of a degree-four vertex. Equality in the degree-sum bound forces all five to have degree four. Two of them and a degree-at-least-two common nonneighbor touch at least nine omissions, since just one edge is internal to the triple. If all degrees are at most three, the degree sum forces at least ten vertices of degree three. An independent triple among them also touches nine omissions.")),
                    Paragraph(Text("For attainment, omit three disjoint copies of K₄ and a cycle on the remaining n − 12 vertices. The omitted graph has 18 + (n − 12) = k + 10 edges and maximum degree three. Every triple touches at most nine omissions, so at least k + 1 omissions are disjoint from it."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-four-outer"),
                    ResolutionKind.Proved)))));
}
