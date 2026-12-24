using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class CompleteMobileFivePointDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/ndjatchi2026mobilevisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary and completely mobile mutual visibility both have maximum four on every segment disjointness graph of five planar points in general position.",
        H("Completely mobile visibility on five-point segment graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("five-point-complete-mobile-visibility"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result"),
                H("Exact maxima for ordinary and complete mobility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 8(4) asks about completely mobile visibility, requiring each robot to visit every vertex. "
                        + "The theorem covers every injective map of five points into the real plane with no collinear triple. "
                        + "The vertices of geometricSegmentGraph are actual closed segments, with set disjointness as adjacency.")),
                    Paragraph(Text(
                        "A finite trace starts at its launch and consists of injective assignments of fixed labels to vertices. "
                        + "Each consecutive move slides one label along an edge into a previously vacant vertex and fixes every other label. "
                        + "At every state each pair of labels admits a shortest walk in the original host avoiding all other labels. "
                        + "For every label i and every host vertex v there must be a state s in the same trace with s(i) = v.")),
                    Paragraph(Text(
                        "There is a fully covering trace for four labels, and every natural label count admitting such a trace is at most four. "
                        + "There is an ordinary mobile starting set of size four, and every ordinary mobile starting set has size at most four. "
                        + "The geometry proof checks that every orientation sign table satisfying the necessary conditions matches a representative up to point relabeling and global sign reversal. "
                        + "The induced permutation of unordered endpoint pairs identifies the actual closed-segment graph with one of three representative graphs.")),
                    Paragraph(Text(
                        "Four-label certificates check legal moves, shortest-walk visibility and each label's visits to every vertex. "
                        + "Graph isomorphisms transport the whole trace while keeping robot identities fixed. "
                        + "For the ordinary upper bound, the first representative has one visible set of size at least five and it admits no slide through visible sets. "
                        + "On the second, each such set lies in a slide-closed component with a vertex omitted throughout. The third has no such visible set. "
                        + "For positive k, taking occupied sets along the labeled trace gives ordinary mobility, since even one label's visits suffice for collective coverage. "
                        + "The launch has k occupied vertices by injectivity. Applying this to the four-label witness gives the ordinary lower bound, "
                        + "and applying the ordinary upper bound gives the labeled upper bound. The case k = 0 satisfies the bound directly.")),
                    Paragraph(Text(
                        "The result treats the five-point specialization of the completely mobile question and asserts existence of a launch for the four-label trace."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ndjatchi-2026-five-point-complete-mobile-visibility"),
                    ResolutionKind.Proved))),
        []));
}
