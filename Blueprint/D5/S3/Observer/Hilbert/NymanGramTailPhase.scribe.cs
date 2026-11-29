using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanGramTailPhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two centered periodic prefix sums bound the error in the omitted Nyman Gram integral.",
        H("Phase correction for the omitted Nyman Gram entries"),
        Blocks(
            Paragraph(Text(
                "For natural indices k, l and cutoff M, all positive, the omitted Gram entry "
                + "integrates the product of the two centered fractional-part functions over "
                + "0 < x <= 1/M. On the reciprocal cell indexed by j, starting at j = M, "
                + "the functions are (j mod k)/k and (j mod l)/l. The cell mass is 1/(j(j+1)).")),
            Describe.Lean(
                DescribeId.Create("actual-gram-tail-bound"),
                DeclarationHandle.Create("D5/S3/Observer/Hilbert/NymanGramTailPhase.actual_gram_tail_bound"),
                H("Cubic remainder for the actual omitted Gram integral"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lvert, Sp, F.Id("G"), Minus, F.Id("A"), Rvert, Le,
                    Frac, Grp(Seq(D(2), F.Id("E"))),
                    Grp(Seq(F.Id("M"), Open, F.Id("M"), Plus, D(1), Close,
                        Open, F.Id("M"), Plus, D(2), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "G is the actual omitted Gram entry. Write p for the least common multiple of k "
                        + "and l and take the mean of their residue product over p cells. A is this mean "
                        + "divided by M, plus D divided by M(M+1). Here D averages the first centered "
                        + "prefix at lengths 1 through p for the sequence starting at M.")),
                    Paragraph(Text(
                        "E is the maximum absolute second centered prefix at lengths 0 through p. "
                        + "Both centered prefixes repeat with period p. The first Abel summation "
                        + "replaces the centered residue product by its prefix against the first differences "
                        + "of the reciprocal cell masses. The second weights the cumulative sums of the "
                        + "centered first prefix by the second differences. The first differences are positive, decreasing, "
                        + "and have initial value 2/(M(M+1)(M+2)). Both boundary terms vanish.")),
                    Paragraph(Text(
                        "This bound concerns a Gram product of two centered fractional-part terms. "
                        + "The anchor moment with an extra cell-coordinate weight requires a different "
                        + "estimate."))),
                DescribeRole.Theorem)),
        []));
}
