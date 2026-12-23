using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class OmegaOddModEightDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/OmegaOddModEight.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficient of q raised to 8n+6 in q times omega is divisible by eight for every natural number n.",
        H("The shifted omega series modulo eight"),
        Blocks(
            Node("omega-eight", "Divisibility by eight", "result",
                "This is the second congruence of Theorem 3.4 of Andrews, Passary, Sellers and Yee. Write the signed count at degree K as a sum over odd integers satisfying ad+b²=K. Terms with negative d cancel. For K congruent to six modulo eight, the ordered positive factor pairs correspond to fixed points of Zagier’s involution. Two coordinate exchanges reduce their parity to the count of positive solutions of 2b²+4z²=K with odd b. The Lambert correction has the same parity, so the normalized coefficient vanishes modulo eight. Inverting a series supported at multiples of eight preserves the conclusion.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
