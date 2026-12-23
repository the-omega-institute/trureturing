using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class AharoniBergerJooLineGraphRefutationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMatchings/aharonibergerjoo2026matchability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The line graph of K(2,3) has independent dominators of size at most one for every independent target.",
        H("A counterexample to Aharoni–Berger–Joó Conjecture 4.8"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("aharoni-berger-joo-line-graph-bound-refuted"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Domination/AharoniBergerJooLineGraphRefutation.result"),
                H("The six-edge complete bipartite counterexample"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Conjecture 4.8 concerns the maximum, over independent targets in the line graph, "
                        + "of the minimum size of an independent set dominating that target. The formal "
                        + "domain consists of finite loopless multigraphs with an edge, excluding graphs "
                        + "isomorphic to the five-cycle. Each edge occurrence gives its own line-graph "
                        + "vertex, and distinct occurrences are adjacent when their endpoints meet.")),
                    Paragraph(Text(
                        "Both the target and its dominator are matchings. Every target edge must meet "
                        + "an edge of the dominator, with self-intersection allowed. The dominator can "
                        + "use edges outside the target. After clearing the positive maximum endpoint "
                        + "degree sum, the conjecture requires a target for which every such dominator "
                        + "satisfies the bound.")),
                    Paragraph(Text(
                        "The graph K(2,3) has six edges, excluding the five-cycle by edge count. "
                        + "Each endpoint degree sum is five. An empty target uses the empty matching, "
                        + "a singleton dominates itself, and a two-edge target is dominated by one edge "
                        + "joining the left endpoint of its first edge to the right endpoint of its second. "
                        + "The two left vertices bound every matching by two. Every target therefore has "
                        + "a dominator of size at most one, whose size times five is strictly below six. "
                        + "The witness is connected and simple, so it also belongs to the convention "
                        + "that permits loops."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aharoni-berger-joo-2026-line-graph-independent-domination"),
                    ResolutionKind.Refuted)))));
}
