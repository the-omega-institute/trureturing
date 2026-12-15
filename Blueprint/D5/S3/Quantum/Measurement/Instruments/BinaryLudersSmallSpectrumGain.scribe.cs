using static StrataLint.Scribe.DefinitionDsl;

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
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For ordered nodes a < b, one binary observation is sufficient. The two inverse "
                    + "columns differ by opposite entries of magnitude 1/(b − a), so the gain is "
                    + "1/(b − a). The distance-one witnesses are the two pure spectral populations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-luders-three-value-gain"),
                DeclarationHandle.Create(Module + "three_value_gain"),
                H("Three spectral values"),
                StatementSource.WithoutFormula(),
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
                        + "in the Bernstein basis. The adjacent columns have opposite signs in each "
                        + "row. The estimate for the nonadjacent pair follows by comparing its "
                        + "triangle bound with the larger adjacent distance. "
                        + "[Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)")),
                    Paragraph(Text(
                        "At fixed distinct relative offsets, moving the nodes to a common limit with "
                        + "scale h makes the two-value gain proportional to h⁻¹ and the three-value "
                        + "gain of order h⁻². The three-value numerator lies between one and two "
                        + "throughout the closed interval."))),
                DescribeRole.Theorem))));
}
