using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class LimitingLambertModFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/LimitingLambertModFour.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The main term in the finite transform has coefficients divisible by four at all degrees congruent to one modulo four.",
        H("A Lambert correction for the limiting series"),
        Blocks(
            Node("two-color-main-coefficient", "Main coefficient", "contribution",
                "At degree m take the coefficient of the product of the prefactor and the signed mock series B of Section 5 of Banerjee, Bringmann and El Bachraoui. Truncating the factors and summands at m+1 preserves the coefficient.",
                DescribeRole.Definition),
            Node("two-color-lambert-four", "Cancellation on the progression 4n+1", "result",
                "For every natural number n the main coefficient at 4n+1 is divisible by four. Comparing the series at opposite arguments extracts the odd terms. A weighted telescoping sum reduces the remaining parity question to triples of positive odd integers with x²+2yz=8n+3 and x distinct from y. A five-branch involution preserves the equation and has no fixed point.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
