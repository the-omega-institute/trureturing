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
                "For every natural number n the coefficient c(8n+6) is congruent to zero modulo eight. Theorem 1.5 of Banerjee, Bringmann and El Bachraoui proves this conjecture. Their transform gives twice the main coefficient at 8n+5 plus the shifted omega coefficient at 8n+6. A weighted telescope and an involution on positive odd triples with x²+2yz=8m+3 and x distinct from y show that the main coefficient at 4m+1 is divisible by four. Watson’s expansion, the triangular identity of Gauss and cancellation of the signed divisor count give divisibility by eight for the shifted omega coefficient.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
