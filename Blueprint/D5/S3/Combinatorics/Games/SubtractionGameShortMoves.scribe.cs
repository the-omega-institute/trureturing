using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class SubtractionGameShortMovesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-move payoff profiles give the initial cases for the three-move induction.",
        H("Two-move payoff profiles"),
        Blocks(Describe.Lean(DescribeId.Create("two-move-score-agreement"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Games/SubtractionGameShortMoves.score_agreement"),
            H("Score agreement with two moves"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For two moves, the profile below the larger move follows the smaller move alone. "
                + "When the larger move is at least twice the smaller, the larger move attains both extrema "
                + "once it is legal. For closer moves, the short-move invariant supplies the same payoff comparison."))),
            DescribeRole.Theorem))));
}
