using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class SubtractionGameConjectureSixteenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/bhagatkulkarnilarssonmurali2026tiebreaking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Either spacing condition in Conjecture 16 gives score agreement at every heap.",
        H("Zero-sum scores and antagonistic play with three moves"),
        Blocks(Describe.Lean(DescribeId.Create("conjecture16"),
            DeclarationHandle.Create(Module + ".conjecture16"), H("Agreement at every heap"),
            StatementSource.FromLean(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "The zero-sum recurrence maximizes the move minus the continuation score. "
                + "The antagonistic recurrence maximizes the mover's payoff, then minimizes "
                + "the opponent's payoff among ties. A legal move realizing both extrema "
                + "gives scoreAt as the integer difference of firstAt and secondAt by induction. "
                + "For a legal move of size s, the payoff candidate is s plus the opponent's "
                + "payoff at the smaller heap, paired with the mover's payoff there. "
                + "The payoff table selects an optimal legal candidate, using zero only at terminal heaps.")),
                Paragraph(Text(
                    "The proof follows AlyciaBHZ's block induction and two-move comparison. "
                    + "The narrower moves and the largest move determine the two alternating phases. "
                    + "In the intermediate spacing range, add the difference between the largest "
                    + "and middle move repeatedly until the remainder reaches the middle-move cutoff. "
                    + "The first crossing determines the profile used in the induction."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("bhagat-kulkarni-larsson-murali-conjecture-16"),
                ResolutionKind.Proved)))));
}
