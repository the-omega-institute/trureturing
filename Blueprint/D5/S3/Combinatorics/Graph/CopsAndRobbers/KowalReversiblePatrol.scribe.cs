using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class KowalReversiblePatrolDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/kowal2026reversiblepatrol");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed patrol on a four-arm tree captures almost surely at radius zero, with both triod parameters equal to two.",
        H("Strictness of Kowal's almost-sure patrol bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kowal-reversible-patrol-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A nine-vertex tree with geometric survival decay"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Four paths of length two meet at a common centre. A triod of largest size uses three full arms and has size two. Its omitted tip has distance two from the triod, and every vertex is within two of the centre. The two triod parameters are therefore both two.")),
                    Paragraph(Text("On the fixed walk D, B, A, B, C, a trial starts at the tip of A and takes one of two copies of the B excursion, then goes to D, A, A or C according to its two fair bits. The robber moves first in each round. Capture is tested after either player's move. The robber sees the full physical cop history and remembers his own moves. The four physical histories coincide through the return from B to the centre. A survivor must be on A, C or D, and the corresponding outward sweep traps him.")),
                    Paragraph(Text("The cop returns to the original index of A and waits there to complete sixteen moves. Given any surviving history, at most three of the four equally likely completions survive the next trial. The survival probability after n trials is at most (3/4) to the power n, and hence eventual capture at radius zero has probability one.")),
                    Paragraph(Text("Kowal's Theorem 2 gives sure radius one from the largest-triod size two. The bound in Theorem 3 is one from the minimum eccentricity two. Thus the almost-sure radius zero is strictly below both, even though the two rounded triod parameters agree."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kowal-reversible-patrol-radius"), ResolutionKind.Refuted))),
        []));
}
