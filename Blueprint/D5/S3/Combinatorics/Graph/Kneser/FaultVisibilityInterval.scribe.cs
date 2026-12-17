using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityIntervalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval.";
    private const string Range = "For natural k and n with 52 ≤ n, n ≤ k + 3, and k + 10 ≤ ⌊3n/2⌋, ";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Range + "the attained mutual and outer fault-visibility maxima in K(n, 2) are (n choose 2) − k − 7 and (n choose 2) − k − 10, respectively.",
        H("Kneser visibility maxima on the subcubic interval"),
        Blocks(
            Paragraph(Text("This interval lies within Problem 1 of Cicerone (arXiv:2612.20000v1). Vertices of K(n, 2) are ground pairs, adjacent when disjoint. Distinct nonadjacent vertices have a ground triple as their union. Their original shortest paths have length two, with one possible internal vertex for each ground pair disjoint from the triple. A triple requiring the visibility condition must leave at least k + 1 omitted pairs disjoint from it.")),
            Describe.Lean(DescribeId.Create("kneser-interval-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_interval_exact"),
                H("Exact mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(Range + "the greatest attainable cardinality under MutualShortest is (n choose 2) − k − 7. The condition applies to distinct nonadjacent pairs of selected vertices, so a ground triple is active when it contains at least two selected pairs.")),
                    Paragraph(Text("For the upper bound, thin a putative larger selection to k + 6 omissions. An active triple can meet at most five omitted edges. If the omitted graph has no universal vertex, every vertex belongs to an active triple. A vertex with two nonneighbors can use both. If a vertex has a unique nonneighbor, their nonedge extends to an active triple because the two endpoints cannot both be adjacent to every other vertex under the edge budget. Thus the maximum degree is at most five. The degree sum forces at least fifteen vertices of degree at least two, including an independent triple that meets at least six edges.")),
                    Paragraph(Text("With a universal vertex, the residual graph off its star has r = k + 7 − n edges, where r ≥ 4 and 2r + 3 ≤ n. There are at least two isolated leaves. If a residual vertex has degree at least three, use it with two isolated leaves. If the maximum residual degree is two, use a degree-two vertex, an endpoint of an edge away from it, and an isolated leaf. If the residual graph is a matching, use one endpoint from each of three edges. In every case the triple spans at most one residual edge and meets at least three. Its three star edges bring the total to at least six.")),
                    Paragraph(Text("For attainment, omit a full star and a matching of k + 8 − n edges on its leaves. There is room for the matching because 2(k + 8 − n) ≤ n − 1. The k + 7 omissions include at least two star edges inside every triple through the center, so such triples are inactive. Each leaf has omitted degree at most two, and an active triple therefore leaves at least k + 1 disjoint omissions."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-interval-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-interval-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_interval_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(Range + "the greatest attainable cardinality under OuterShortest is (n choose 2) − k − 10. The condition applies to distinct nonadjacent pairs with at least one selected endpoint, so a ground triple is active when it contains at least one selected pair.")),
                    Paragraph(Text("Thin a putative larger selection to k + 9 omissions. Every vertex belongs to an active triple, giving omitted degree at most eight. An active triple can meet at most eight omitted edges. The degree sum first supplies at least ten vertices of degree at least two. Extending any vertex to an independent triple with one such vertex reduces the degree cap to six. The degree sum then gives at least thirteen vertices of degree at least two. Choose one of them nonadjacent to the vertex under consideration. Extending that nonedge to an independent triple shows the endpoints have degree sum at most eight, so their closed neighborhoods cover at most ten vertices. A second vertex of degree at least two outside both neighborhoods now reduces the cap to four.")),
                    Paragraph(Text("A degree-four vertex must neighbor every other vertex of degree at least three. A contrary nonedge extends to an independent triple with a vertex of degree at least two, meeting at least nine omissions. There can then be at most five vertices of degree at least three, so the degree sum is at most 2n + 10. This contradicts k + 9 ≥ n + 6. If the cap is three, at least twelve vertices have degree three and contain an independent triple, which again meets nine omissions.")),
                    Paragraph(Text("For attainment, take the cycle on the n ground vertices indexed from 0 to n − 1. Add the disjoint matching joining i to i + ⌊n/2⌋ for 0 ≤ i < ⌊n/2⌋. The two edge sets are disjoint and the union has n + ⌊n/2⌋ = ⌊3n/2⌋ edges and maximum degree three. Omit any k + 10 of these edges. Every triple meets at most nine omissions, leaving at least k + 1 disjoint from it."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-interval-outer"),
                    ResolutionKind.Proved)))));
}
