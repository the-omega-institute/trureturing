using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.MetaFibonacci;

internal sealed class IsgurCeilingRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence";
    private static readonly LibraryNoteRef Isgur =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/isgur2012nestedceiling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Summing a nested ceiling identity over a complete period determines the lag residues.",
        H("Lag residues in the Isgur–Kuznetsov–Tanny recurrence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ceiling-division"),
                DeclarationHandle.Create(Module + ".ceilDiv"),
                H("Integer ceiling division"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Isgur),
                Blocks(Paragraph(Text(
                    "For positive q, the ceiling of x/q is the Euclidean quotient of x + q − 1 by q "
                    + "for every integer x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("conjecture-three-two"),
                DeclarationHandle.Create(Module + ".conjecture_3_2"),
                H("Conjecture 3.2 with global lag-residue counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Isgur),
                Blocks(
                    Paragraph(Text(
                        "Let q ≥ 2. Substitute the ceiling of n/q into equation (1.1), with q outer "
                        + "terms, q − 1 inner terms per outer term, and additive constant zero. "
                        + "Assume the resulting identity for every integer n above a fixed threshold. "
                        + "The shifts and lags are integers, which includes the positive lags of the source.")),
                    Paragraph(Text(
                        "Across the whole array, the zero residue occurs zero times and each "
                        + "nonzero residue occurs exactly q times. In particular, q divides none of "
                        + "the lags, and q times the sum of the shifts equals the sum of the lags.")),
                    Paragraph(Text(
                        "Write each lag as q times its Euclidean quotient plus its remainder. "
                        + "At n = qm + r, each inner ceiling is m minus that quotient plus "
                        + "the indicator that its remainder is less than r. Sum the reduced identity "
                        + "over q consecutive values of m inside the tail.")),
                    Paragraph(Text(
                        "At r = 0 the period sum fixes the sum of the quotient-adjusted shifts. "
                        + "For 1 ≤ r ≤ q it gives exactly q(r − 1) remainders less than r. "
                        + "Consecutive differences give the residue counts. Summing these thresholds "
                        + "by lag recovers the remainder sum, which gives the shift balance."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("isgur-kuznetsov-tanny-2012-conjecture-3-2"),
                    ResolutionKind.Proved)))));
}
