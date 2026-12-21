using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class SegmentDisjointnessComparisonDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/ndjatchi2026mobilevisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary mobile mutual visibility is incomparable with both outer and dual visibility on five-point segment disjointness graphs.",
        H("Mobile versus outer and dual segment visibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("segment-disjointness-comparison"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result"),
                H("Two strict comparisons"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 8(4) of the source asks how mobile visibility compares with the dual and outer variants. "
                        + "The theorem uses geometricSegmentGraph on the subtype of actual real closed segments joining distinct points. Two vertices are adjacent exactly when their segments are disjoint. "
                        + "Both point configurations are in general position and both graphs are connected.")),
                    Paragraph(Text(
                        "Visibility of a pair requires an original-host shortest path whose internal vertices lie outside the occupied set. "
                        + "Mutual visibility requires both endpoints occupied, outer visibility requires at least one occupied, and dual visibility requires endpoints in the same occupancy class. "
                        + "A mobile set additionally admits a sequence of single-token slides along host edges through mutual-visibility states whose union covers the host.")),
                    Paragraph(Text(
                        "Take A = ((0,0),(1,1),(2,4),(3,9),(4,16)) and B = ((0,0),(0,3),(1,1),(1,2),(3,1)). "
                        + "For the finite certificates, index the ten segments lexicographically by their endpoint pairs. This bijection gives the graph isomorphism that transfers the certificate comparisons to the actual closed-segment graphs. "
                        + "On A the unique mutual-visibility set of size at least five is both outer and dual, and it has no legal slide to a distinct visible set. "
                        + "Every mobile set has size at most four, while this static witness has size five.")),
                    Paragraph(Text(
                        "On B the four occupied segments numbered 0, 2, 3 and 9 admit slides from 0 to 7, 2 to 8, 3 to 4, 7 to 6, 9 to 1 and 1 to 5. "
                        + "Each state satisfies mutual visibility and all ten vertices occur in their union. The finite certificates exclude every outer and every dual set of cardinality at least four. "
                        + "The opposing strict cardinality bounds prove incomparability with both static variants.")),
                    Paragraph(Text(
                        "The resolution concerns the comparison clause of Section 8(4). The completely mobile version also raised there requires every individual robot to visit every vertex and remains open here."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ndjatchi-2026-segment-disjointness-comparison"),
                    ResolutionKind.Proved))),
        []));
}
