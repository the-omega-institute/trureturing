using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class SubtractionGameTransitionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternating largest-move blocks transport the payoff comparison to every heap.",
        H("Transitions between largest-move blocks"),
        Blocks(Describe.Lean(DescribeId.Create("large-move-agreement"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Games/SubtractionGameTransitions.ShortMove.LargeMove.all_heaps"),
            H("Agreement when the largest move is at least twice the middle move"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The remainders below the largest move inherit two-move payoff bounds. In "
                + "alternating blocks the largest move exchanges the profiles and adds its "
                + "size to the mover's coordinate. The bounds compare the remaining legal moves."))),
            DescribeRole.Theorem))));
}
