using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class SubtractionGameRecurrenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The separate score and payoff recurrences describe the same legal moves.",
        H("Score and payoff recurrences"),
        Blocks(Describe.Lean(DescribeId.Create("actual-score"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Games/SubtractionGameRecurrence.ShortMove.actual_score"),
            H("The score evaluator satisfies the zero-sum recurrence"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The score at a terminal heap is zero. At a nonterminal heap it is the maximum "
                + "over legal moves of the move size minus the score at the strictly smaller heap. "
                + "The array prefix invariant identifies each lookup with that smaller heap's score."))),
            DescribeRole.Theorem))));
}
