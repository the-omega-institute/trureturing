using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.LittsGame;

internal sealed class LeadReversalsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/MeasureTheory/laschos2026litts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict-win lead can change sign twice for two words of equal length and equal probability.",
        H("Two lead reversals in Litt’s game"),
        Blocks(Describe.Lean(
            DescribeId.Create("laschos-litts-two-lead-reversals"),
            DeclarationHandle.Create(Gid),
            H("Positive, negative and positive lead at horizons 26, 27 and 33"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Draw the letters 0, 1 and 2 independently, with respective probabilities 16/21, 4/21 and 1/21. These probabilities are positive and sum to one. Alice counts the length-17 word consisting of eight zeros, a two and eight zeros. Bob counts the length-17 word consisting of a one, nine zeros, a one and six zeros. Each matching window contributes once, including windows that overlap, and both players count in the same string.")),
                Paragraph(Text("The words are distinct and their product probabilities are equal. Their weighted proper self-overlap polynomials differ, as the coefficient at shift nine is positive for Alice and zero for Bob. The mean of Bob’s count minus Alice’s is zero at every horizon. For every string of length at most 33, the sum of the two counts is at most two. The probability that Bob has strictly more hits minus the probability that Alice has strictly more hits is positive at 26, negative at 27 and positive at 33.")),
                Paragraph(Text("Each possible start has the corresponding word probability as its marginal. A pair of starts with compatible letter constraints has probability equal to the product of the probabilities at the prescribed positions, counting each position once. Incompatible constraints contribute zero. Every two-hit outcome for one word has exactly one increasing pair of starts. With zero mean score and at most two hits in total, the strict-win lead equals the mass of Alice’s two-hit outcomes minus the mass of Bob’s two-hit outcomes.")),
                Paragraph(Text("Let C be the common word probability multiplied by (16/21) to the eighth power and by 1/21. The sums over pairs of starts give lead divided by C equal to 1, −2/7 and 635501848/1801088541 at the three horizons. Since C is positive, this answers the first sentence of Laschos’s Question 12(2)."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("laschos-2026-litts-lead-reversals"), ResolutionKind.Proved))),
        []));
}
