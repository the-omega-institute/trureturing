using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class LimitingTwoColorModFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficient of degree 8n+4 in the limiting two-color partition series is divisible by four for every natural number n.",
        H("A congruence for the limiting two-color partition series"),
        Blocks(
            Node("limiting-two-color-coeff", "Finite coefficient extraction", "cCoeff",
                "For each natural number N, sum the coefficients of degree N over k from zero through N. The kth summand starts with q to the power 2k+1. For j from zero through N multiply by one plus q to the power 2k+2+2j and divide by the square of one minus q to the power 2k+1+2j. Each omitted factor is one through degree N.",
                DescribeRole.Definition),
            Node("limiting-two-color-congruence", "Divisibility by four", "result",
                "For every natural number n, cCoeff at 8n+4 is congruent to zero modulo four. Theorem 1.4 of Banerjee, Bringmann and El Bachraoui gives the congruence. In this formalization a telescoping sum in a truncated series ring isolates the mock theta contribution. Watson’s expansion and the triangular number identity of Gauss reduce the divisibility claim to one for an auxiliary coefficient congruent to twice a count modulo four. The counted terms correspond to odd integer triples with a positive first coordinate a, with a less than d+b and with ad plus the square of b equal to 4(2n+1). A fixed-point-free involution makes the count even.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
