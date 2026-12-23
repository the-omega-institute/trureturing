using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class OmegaSignedCoefficientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/OmegaSignedCoefficient.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At even degrees the square of the fourth Euler product converts the shifted omega series into a finite sum of signed divisor counts.",
        H("A signed count for the even coefficients of the shifted omega series"),
        Blocks(
            Node("omega-normalized", "The normalized coefficient", "weighted",
                "At degree K multiply q times omega by the square of the product of one minus q to the power 4j for j from one to K. Higher factors leave this coefficient unchanged.",
                DescribeRole.Definition),
            Node("omega-signed", "The signed count", "signed",
                "For i and j from zero to K subtract i(i+1) and 3j²+3j+1 from K. A positive remainder divisible by 2j+1 contributes twice the sign given by the parity of j. All other pairs contribute zero.",
                DescribeRole.Definition),
            Node("omega-signed-exact", "Equality at even degrees", "result",
                "For every natural number n the normalized coefficient at 2n equals the signed count there. Watson’s expansion supplies the divisor condition. The triangular number identity of Gauss supplies the shift i(i+1). The zero remainder has odd degree and drops out.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
