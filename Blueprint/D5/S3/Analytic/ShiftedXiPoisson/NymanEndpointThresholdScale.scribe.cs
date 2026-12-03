using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanEndpointThresholdScaleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nyman derivative thresholds for a moving upper pair",
        H("The threshold scale as two upper depths approach one"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-endpoint-threshold"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.eventually_unique_endpoint_threshold"),
                H("A unique derivative threshold for the upper pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "Set b = 1 − ε² and let g be the interpolation residual quotient for the upper "
                    + "set {1,b}. For every fixed even order k, including zero, all sufficiently "
                    + "small positive ε give a unique zero of g⁽ᵏ⁾ in (0,b). The normalized derivative "
                    + "has a positive sign at x = ε and a negative sign at x = 1/2. Continuity gives "
                    + "the zero. The fixed-block odd derivative bound gives strict decrease of "
                    + "g⁽ᵏ⁾ throughout (0,b)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("endpoint-threshold-scale"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointThresholdScale.endpoint_threshold_scale"),
                H("The exact scale of the derivative threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix an even k, including zero. For any real-valued function z of ε such "
                        + "that z(ε) lies in (0,1−ε²) and g⁽ᵏ⁾(z(ε)) = 0 for all sufficiently small "
                        + "positive ε, z(ε) raised to k+2 and divided by ε tends to 2(k+1).")),
                    Paragraph(Text(
                        "Write b = 1−ε² with 0 < ε < 1. After division by the node polynomial, "
                        + "the subtracted interpolant's slope term is −(2−ε)/(ε(1−ε)²(b−x)). "
                        + "Separate that term and the rational terms at zero to obtain, for 0 < x < b, "
                        + "ε x^(k+2) g⁽ᵏ⁾(x)/k! = ε Rₖ(ε,x) − x^(k+2) Sₖ(ε,x). "
                        + "The coefficients are continuous at (0,0), where Rₖ = 4(k+1) and Sₖ = 2.")),
                    Paragraph(Text(
                        "At every fixed x in (0,1) the derivative eventually has negative sign, "
                        + "so strict decrease puts the root below x and forces z(ε) to tend to zero. "
                        + "At the root the normalized power equals Rₖ/Sₖ, giving the stated limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock"))
        ]));
}
