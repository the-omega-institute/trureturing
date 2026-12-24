using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class OmegaZagierCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted divisor count at each degree 8n+6 cancels twice its Lambert convolution modulo four.",
        H("Cancellation in Watson’s signed divisor count"),
        Blocks(
            Node("omega-zagier-signed", "Signed count", "signed",
                "For i and j from zero through K subtract i(i+1) and 3j²+3j+1 from K. If the remainder is positive and divisible by 2j+1, include one for even j and minus one for odd j.",
                DescribeRole.Definition),
            Node("omega-zagier-correction", "Lambert convolution", "correction",
                "Sum the signed count at K−4ab over ordered positive integers a and b with 4ab at most K.",
                DescribeRole.Definition),
            Node("omega-zagier-result", "Divisibility by four", "result",
                "For every natural number n set K equal to 8n+6. Four divides the signed count at K plus twice the correction at K. Encode the count by odd triples with ad+b²=K. Negative d cancels with the term indexed by (−d,−a,b). Positive factor pairs with a less than d correspond to fixed points of Zagier’s involution. Two coordinate exchanges reduce their parity to the count of positive solutions of 2b²+4z²=K with odd b. The correction has the same parity.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
