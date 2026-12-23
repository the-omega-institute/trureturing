using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class LimitingTwoColorModEightDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every coefficient of degree 8n+6 in the limiting two-color partition series is divisible by eight.",
        H("The limiting two-color partition congruence modulo eight"),
        Blocks(
            Node("limiting-two-color-eight", "The second congruence of Andrews and El Bachraoui", "result",
                "For every natural number n the coefficient c(8n+6) is congruent to zero modulo eight. Theorem 1.5 of Banerjee, Bringmann and El Bachraoui proves this conjecture. The finite transform writes the coefficient as twice the main coefficient at 8n+5 plus the shifted omega coefficient at 8n+6. The former is divisible by four and the latter by eight.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
