using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityPostSubcubicMutualDocument : IScribeDocumentDefinition
{
    private const string Statement =
        "For natural n and k with n ≥ 100 and ⌊3n/2⌋ < k + 10 ≤ 2n − 4, the greatest " +
        "cardinality of a MutualShortest selection in K(n, 2) is (n choose 2) − m. " +
        "Take m = k + 7 if k + 7 ≤ ⌊(3n − 3)/2⌋. Otherwise take m = k + 8 if " +
        "k + 8 ≤ ⌊3n/2⌋, then m = k + 9 if k + 9 ≤ ⌊(3n + 3)/2⌋, and m = k + 10 " +
        "if all three tests fail. The value is attained.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Statement,
        H("Exact mutual Kneser visibility above the subcubic interval"),
        Blocks(
            Describe.Lean(DescribeId.Create("kneser-post-subcubic-mutual-exact"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact"),
                H("Four-branch mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(Statement)),
                    Paragraph(Text("This interval lies within Problem 1 of Cicerone (arXiv:2612.20000v1). MutualShortest requires k + 1 internally disjoint original shortest paths, with internal vertices outside the selection, for each distinct nonadjacent pair of selected vertices. Such a pair has a ground triple as its union. An active ground triple spans at most one omitted pair and must leave at least k + 1 omitted pairs disjoint from it.")),
                    Paragraph(Text("The upper bound tests one fewer omission than the proposed value. A feasible omission graph at any tested count has a universal vertex. Without one, every vertex lies in an active triple and has degree at most eight. The degree sum forces at least sixteen vertices of degree at least three. Two of them outside the closed neighborhood of a vertex of degree at least four would touch at least nine edges together with it. With maximum degree three, an independent triple of degree-three vertices also touches nine edges.")),
                    Paragraph(Text("Delete the universal center. On the leaves, every pair extends to an active triple with a positive-degree leaf nonadjacent to both. At k + 6 omissions the residual touch cap is two, which forces degree zero and contradicts the positive residual edge count. For caps three, four, and five, the degree sums are at most n − 1, n − 1 + 3, and n − 1 + 6, respectively. Adding the full star gives the three tested capacities.")),
                    Paragraph(Text("For attainment, keep the full star and build zero, one, or two disjoint triangles with a matching on the other leaves, or a cycle for the last branch. A triangle touched by t selected leaves contributes at most t + 1 edges for positive t. Every leaf triple therefore satisfies its branch cap, which survives deleting residual edges to reach m. Each triple through the center spans at least two omitted star edges. The complement of the omitted pairs attains the stated cardinality."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-post-subcubic-mutual"),
                    ResolutionKind.Proved)))));
}
