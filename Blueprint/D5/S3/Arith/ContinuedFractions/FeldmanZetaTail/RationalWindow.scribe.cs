using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail;

internal sealed class RationalWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/RationalWindow";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Asymptotics/feldman2026anomalous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational bounds determine the floor of Feldman’s third complete quotient.",
        H("Möbius floor window for Feldman’s continued fraction"),
        Blocks(
            Paragraph(Text("This window supplies a floor comparison for the continued-fraction target in issue #36631. "
                + "https://github.com/the-omega-institute/trureturing/issues/36631")),
            Describe.Lean(
                DescribeId.Create("feldman-mobius-square"), DeclarationHandle.Create(Module + ".mobSq"),
                H("Square of the continued-fraction Möbius map"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The map mobSq(t, x) is the square of (1 + 2tx)/(t + (2t² + 1)x). "
                    + "For positive real t and x, the unsquared fraction equals 1/(t + 1/(2t + 1/x)). "
                    + "For positive integer t and real x > 1, its initial digits are 0, t, 2t, with x as "
                    + "the third complete quotient and ⌊x⌋ as the third positive-index digit."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-mobius-floor-window"), DeclarationHandle.Create(Module + ".floor_window"),
                H("Floor throughout the strict rational window"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let N ≥ 2 be a natural number and set t = 2N + 1. For every real r strictly between "
                        + "L(t) and U(t), there exists a real x > 1 such that r = mobSq(t, x) and "
                        + "⌊x⌋ = ⌊(12N + 6)/19⌋. The tail bounds place halfTail(N) in this same interval.")),
                    Paragraph(Text("The squared map decreases strictly for x ≥ 0. Comparing the rational endpoints "
                        + "and inverting the map gives 6t/19 < x < 6t/19 + 2/t. The remainder of 12N + 6 modulo 19 "
                        + "keeps this interval below the next integer for N ≥ 2 with N ≠ 4. At N = 4, the direct "
                        + "comparison mobSq(9, 3) < L(9) gives x < 3."))),
                DescribeRole.Theorem))));
}
