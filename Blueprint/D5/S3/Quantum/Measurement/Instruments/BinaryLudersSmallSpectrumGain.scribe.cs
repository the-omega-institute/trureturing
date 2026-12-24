using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class BinaryLudersSmallSpectrumGainDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp total-variation modulus for the binary Lüders count law has closed forms for two and three spectral values.",
        H("Small known spectra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-luders-two-value-gain"),
                DeclarationHandle.Create(Module + "two_value_gain"),
                H("Two spectral values"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("A"), Eq,
                    new Formula.Fraction(D(1), Seq(F.Id("b"), Minus, F.Id("a")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real nodes a < b, the two inverse "
                    + "columns differ by opposite entries of magnitude 1/(b − a), so the gain is "
                    + "1/(b − a). For spectral nodes in [0, 1], the probability law at length one identifies "
                    + "the population. The distance-one witnesses are the two pure spectral populations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-luders-three-value-gain"),
                DeclarationHandle.Create(Module + "three_value_gain"),
                H("Three spectral values"),
                StatementSource.FromAuthor(Disp(ThreeValueGain())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 0 ≤ a < b < c ≤ 1, set x = b − a and y = c − b. At length two the inverse "
                        + "column distances for counts (0, 1) and (1, 2) are (a+c)/(2xy) and "
                        + "(2−a−c)/(2xy), respectively. The distance for (0, 2) is bounded by their "
                        + "maximum, so the gain equals (1 + |a+c−1|)/(2xy). "
                        + "The end values zero and one are allowed.")),
                    Paragraph(Text(
                        "The three inverse rows come from the quadratic Lagrange cardinal polynomials "
                        + "in the Bernstein basis. The products of corresponding entries in adjacent "
                        + "columns are nonpositive. The estimate for the nonadjacent pair follows by comparing its "
                        + "triangle bound with the larger adjacent distance. "
                        + "[Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)")),
                    Paragraph(Text(
                        "At fixed distinct relative offsets, moving the nodes to a common limit with "
                        + "scale h makes the two-value gain proportional to h⁻¹ and the three-value "
                        + "gain of order h⁻². The three-value numerator lies between one and two "
                        + "throughout the closed interval."))),
                DescribeRole.Theorem))));

    private static Formula ThreeValueGain()
    {
        var a = F.Id("a");
        var c = F.Id("c");
        var denominator = Seq(D(2), F.Id("x"), F.Id("y"));
        return Seq(Distance(0, 1), Eq, new Formula.Fraction(Seq(a, Plus, c), denominator),
            Quad, Sp, Distance(1, 2), Eq, new Formula.Fraction(Seq(D(2), Minus, a, Minus, c), denominator),
            Quad, Sp, F.Id("A"), Eq, new Formula.Fraction(
                Seq(D(1), Plus, new Formula.Absolute(Seq(a, Plus, c, Minus, D(1)))), denominator));
    }

    private static Formula Distance(byte left, byte right) =>
        new Formula.Subscript(F.Id("d"), Seq(D(left), Comma, D(right)));
}
