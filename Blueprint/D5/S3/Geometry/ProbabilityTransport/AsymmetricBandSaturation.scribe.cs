using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class AsymmetricBandSaturationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation";
    private const string Digest =
        "Asymmetric saturation on one reference component with compensation on another.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Opposite changes of weight on two reference components"),
        Blocks(Describe.Lean(
            DescribeId.Create("asymmetric-band-saturation"),
            DeclarationHandle.Create(Gid + ".asymmetric_band_saturation"),
            H("Two probability laws within the same reference weight bounds"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let a probability P be the sum of three finite measures R, L and H. "
                    + "Take nonnegative a, b and k with a ≤ 1, kb ≤ a, ka ≤ b and "
                    + "k L(univ) = H(univ). Put C = R + (1 − kb)L + (1 − a)H. "
                    + "The common measure C is finite. The laws C + k(a + b)L and C + (a + b)H are probabilities, "
                    + "each bounded below by (1 − a)P and above by (1 + b)P.")),
                Paragraph(Text(
                    "Expanding the two laws gives low and high coefficients (1 + ka, 1 − a) "
                    + "and (1 − kb, 1 + b). The mass balance cancels the increase and "
                    + "decrease in each law. Comparing each coefficient with the two endpoints "
                    + "gives the measure inequalities. The residuals over C have the same mass.")),
                Paragraph(Text(
                    "For restrictions to disjoint measurable bands, the two coefficients on H "
                    + "are the exact relative weights there. After an increasing scalar readout "
                    + "that orders the bands, the common part and equal residual masses provide "
                    + "the inputs for the exact ordered transport cost."))),
            DescribeRole.Theorem))));
}
