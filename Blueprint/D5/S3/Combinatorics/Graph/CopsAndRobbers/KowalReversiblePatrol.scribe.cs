using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class KowalReversiblePatrolDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/kowal2026reversiblepatrol");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-arm tree has sure capture radius one and almost-sure capture radius zero, even though both triod parameters equal two.",
        H("Kowal's sure and almost-sure patrol radii can differ"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kowal-reversible-patrol-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Counterexample to equality of the sure and almost-sure patrol radii"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The refuted claim says that on every finite tree, the two minimum capture radii agree whenever the two rounded triod parameters agree.")),
                    Paragraph(Text("Four paths of length two meet at a common centre. A triod of largest size uses three full arms and has size two. Its omitted tip has distance two from the triod, and every vertex is within two of the centre. The two triod parameters are therefore both two.")),
                    Paragraph(Text("On the fixed walk D, B, A, B, C, the cop starts at the centre at index zero and reaches the tip of A after ten moves. Each trial starts there and takes one of two copies of the B excursion, then goes to D, A, A or C according to two fair bits. The robber moves first in each round. Capture is tested on placement and after each individual move. The robber sees the full physical cop history and remembers his own moves. The four physical histories coincide through the return from B to the centre. A robber surviving at that point must be on A, C or D, and the corresponding outward sweep traps him.")),
                    Paragraph(Text("Each trial ends at the original index at the tip of A, with waits there as needed. The D and C choices return at move sixteen, and the two A choices reach the tip at move eight and wait there. Given any surviving history at the start of a trial, at most three of the four equally likely choices let the robber survive that trial. The survival probability after n trials is at most (3/4) to the power n, and hence eventual capture at radius zero has probability one.")),
                    Paragraph(Text("For every predetermined legal cop trace, the reachable robber positions contain one of the nonempty sets in the finite certificate. The one-round check removes collisions after each player's move. Arbitrarily long surviving histories have a compatible infinite branch because the robber has finitely many choices at each step. Its moves can be replayed by turn number, with a stay whenever the proposed move would be illegal. The cop receives no robber observations, so any unconditional guarantee would have to win even on the selected cop trace.")),
                    Paragraph(Text("At radius one, visiting the four middle vertices in succession via the centre guarantees capture. The exact radii are therefore zero for almost-sure capture and one for sure capture. The rounded eccentricity bound from Theorem 3 is also one, so the bound is strict at this tree."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kowal-reversible-patrol-radius"), ResolutionKind.Refuted))),
        []));
}
