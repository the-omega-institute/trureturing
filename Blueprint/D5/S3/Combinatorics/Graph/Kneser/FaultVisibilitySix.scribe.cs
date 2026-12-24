using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilitySixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each natural k ≥ 60 at order n = k + 6, the original Kneser graph has exact mutual and outer fault-visibility maxima (n choose 2) − k − 5 and (n choose 2) − k − 8, respectively.",
        H("Kneser visibility maxima at order k + 6"),
        Blocks(
            Paragraph(Text("The order n = k + 6 lies in the range of Problem 1 of Cicerone's arXiv:2612.20000v1. For k ≥ 60, it satisfies 7 ≤ n ≤ 2k + 5 and k + 1 < (n − 3 choose 2). The selected vertices are two-element subsets of an n-element ground set, with adjacency given by disjointness.")),
            Describe.Lean(DescribeId.Create("kneser-plus-six-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_six_exact"),
                H("Exact mutual maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k ≥ 60 and n = k + 6, the greatest attainable mutual cardinality is (n choose 2) − k − 5. Each distinct nonadjacent pair of selected vertices requires k + 1 internally disjoint original shortest paths whose internal vertices are outside the selection.")),
                    Paragraph(Text("A triple containing at least two selected pairs requires k + 1 omitted pairs disjoint from the triple. Thin any larger family to one with k + 4 omissions. Each ground vertex lies in an active triple, so each omitted degree is at most three. The degree sum forces enough vertices of degree at least two to choose three pairwise nonadjacent ones. Their triple is active and meets more than three omitted edges, contradicting the required number of disjoint omissions.")),
                    Paragraph(Text("Omit all k + 5 edges of a full star. A triple containing the center has only one selected pair, so every active triple consists of three leaves. It meets exactly three omitted edges, one per leaf, leaving exactly k + 2 omitted edges disjoint from it. This meets the threshold of k + 1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-six-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-plus-six-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_six_exact"),
                H("Exact outer maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k ≥ 60 and n = k + 6, the greatest attainable outer cardinality is (n choose 2) − k − 8. Each distinct nonadjacent pair with at least one selected endpoint requires k + 1 internally disjoint original shortest paths whose internal vertices are outside the selection.")),
                    Paragraph(Text("A triple containing at least one selected pair requires k + 1 omitted pairs disjoint from the triple. Thin any larger family to one with k + 7 omissions. Every ground vertex lies in an active triple, so its omitted degree is at most six. The degree sum gives at least fourteen vertices of degree at least two and a vertex of maximum degree at least three. An active triple through that vertex and two of the high-degree vertices outside its closed neighborhood meets at least seven omissions. When the maximum degree is three, choose the two other vertices nonadjacent as well.")),
                    Paragraph(Text("Omit a disjoint four-vertex clique and a cycle on the remaining vertices. An active triple has at most two clique vertices. With two, the clique vertices share an omitted edge, which limits the total number of touched omissions to seven. There are k + 8 omissions, so each active triple leaves at least k + 1 disjoint from it."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-plus-six-outer"),
                    ResolutionKind.Proved)))));
}
